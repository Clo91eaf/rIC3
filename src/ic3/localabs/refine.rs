//! A bounded trace probe for deep pipelines. SAT may initially choose
//! internal gate values independently. Compare them with a simulation of
//! its inputs and add definitions only on paths explaining a discrepancy.
//! A miss leaves the full probe available. No proof uses the relaxation.
use crate::{
    BlCex,
    ic3::sim::Simulation,
    transys::{Transys, TransysIf},
};
use cadical::CaDiCaL;
use logicrs::{Lit, satif::Satif};

type Signal = (usize, Lit);

struct Cone<'a> {
    ts: &'a Transys,
    next: Vec<Lit>,
    init: Vec<Lit>,
    sat: CaDiCaL,
    symbols: Vec<Lit>,
    loaded: Vec<bool>,
    values: Vec<Option<bool>>,
    seen: Vec<u8>,
    definitions: usize,
}

impl<'a> Cone<'a> {
    fn new(ts: &'a Transys, last: usize) -> Option<Self> {
        let n = ts.rel.num_var();
        let slots = n.checked_mul(last.checked_add(1)?)?;
        let mut next = vec![Lit::NONE; n];
        let mut init = vec![Lit::NONE; n];
        for v in ts.latch() {
            next[usize::from(v)] = ts.next(v.lit());
            if let Some(x) = ts.init(v) {
                x.try_constant()?;
                init[usize::from(v)] = x;
            }
        }
        let mut sat = CaDiCaL::new();
        sat.new_var();
        sat.add_clause(&[Lit::TRUE]);
        Some(Self {
            ts,
            next,
            init,
            sat,
            symbols: vec![Lit::NONE; slots],
            loaded: vec![false; slots],
            values: vec![None; slots],
            seen: vec![0; slots],
            definitions: 0,
        })
    }

    // Follow register aliases across as many cycles as necessary. An
    // uninitialized register at time zero remains a free input.
    fn resolve(&self, (mut k, mut x): Signal) -> Signal {
        loop {
            let i = usize::from(x.var());
            let driver = if k == 0 { self.init[i] } else { self.next[i] };
            if driver.is_none() {
                return (k, x);
            }
            x = driver.not_if(!x.polarity());
            if k == 0 {
                return (0, x);
            }
            k -= 1;
        }
    }

    fn index(&self, (k, x): Signal) -> usize {
        k * self.next.len() + usize::from(x.var())
    }

    fn symbol(&mut self, signal: Signal) -> Lit {
        let p = self.resolve(signal);
        if p.1.var().is_constant() {
            return p.1;
        }
        let i = self.index(p);
        let slot = &mut self.symbols[i];
        if slot.is_none() {
            *slot = self.sat.new_var().lit();
        }
        slot.not_if(!p.1.polarity())
    }

    fn model(&self, signal: Signal) -> bool {
        let p = self.resolve(signal);
        if let Some(b) = p.1.try_constant() {
            return b;
        }
        let x = self.symbols[self.index(p)];
        // Complete any input outside the current cone with zero.
        let bit = !x.is_none() && self.sat.sat_value(x).unwrap_or(false);
        bit == p.1.polarity()
    }

    // Evaluate positive defining clauses with short circuiting. Deep or
    // cyclic definitions fall back to the ordinary unrolling.
    fn simulate(&mut self, p: Signal, depth: usize) -> Option<bool> {
        let (k, x) = self.resolve(p);
        if x.var().is_constant() {
            return x.try_constant();
        }
        let i = self.index((k, x));
        if let Some(v) = self.values[i] {
            return Some(v == x.polarity());
        }
        if depth >= 256 {
            return None;
        }
        let v = x.var();
        let ts = self.ts;
        if !ts.rel.has_rel(v) {
            return Some(self.model((k, x)));
        }
        let mut bit = false;
        'gate: for c in &ts.rel[v] {
            if !c.last().polarity() {
                continue;
            }
            for &input in &c[..c.len() as usize - 1] {
                if self.simulate((k, input), depth + 1)? {
                    continue 'gate;
                }
            }
            bit = true;
            break;
        }
        self.values[i] = Some(bit);
        Some(bit == x.polarity())
    }

    fn expand(&mut self, mut batch: Vec<Signal>) -> Option<()> {
        let ts = self.ts;
        let start = self.definitions;
        let mut clause = vec![];
        // Give narrow chains enough work per SAT call to amortize a restart.
        for level in 0.. {
            if batch.is_empty() || (level >= 2 && self.definitions - start >= 128) {
                break;
            }
            let mut next = vec![];
            while let Some(p) = batch.pop() {
                let (k, l) = self.resolve(p);
                let v = l.var();
                let i = self.index((k, l));
                if v.is_constant() || self.loaded[i] || !ts.rel.has_rel(v) {
                    continue;
                }
                if self.definitions >= 32_768 {
                    return None;
                }
                self.loaded[i] = true;
                self.definitions += 1;
                for c in &ts.rel[v] {
                    clause.clear();
                    clause.extend(c.iter().map(|&x| self.symbol((k, x))));
                    self.sat.add_clause(&clause);
                }
                next.extend(ts.rel.dep(v).iter().map(|v| (k, v.lit())));
            }
            batch = next;
        }
        Some(())
    }

    fn discrepancies(&mut self, roots: &[Signal], round: u8) -> Option<Vec<Signal>> {
        self.values.fill(None);
        let mut stack = roots.to_vec();
        let mut open = vec![];
        let ts = self.ts;
        while let Some(p) = stack.pop() {
            let (k, l) = self.resolve(p);
            let i = self.index((k, l));
            if l.var().is_constant() || self.seen[i] == round {
                continue;
            }
            self.seen[i] = round;
            if self.model((k, l)) == self.simulate((k, l), 0)? {
                continue;
            }
            if !self.loaded[i] {
                open.push((k, l));
                continue;
            }
            // Keep the model's output but substitute the simulated inputs.
            // In a falsified clause at least one true input in the SAT
            // model must have changed. Follow only those inputs.
            'clause: for c in &ts.rel[l.var()] {
                if self.model((k, c.last())) {
                    continue;
                }
                let inputs = &c[..c.len() as usize - 1];
                for &x in inputs {
                    if self.simulate((k, x), 0)? {
                        continue 'clause;
                    }
                }
                stack.extend(inputs.iter().map(|&x| (k, x)).filter(|&p| self.model(p)));
            }
        }
        Some(open)
    }
}

pub(super) fn search(ts: &Transys, last: usize, stop: impl Fn() -> bool) -> Option<BlCex> {
    if stop() || ts.bad.len() != 1 {
        return None;
    }
    let mut cone = Cone::new(ts, last)?;
    let mut roots = vec![];
    for k in 0..=last {
        for c in ts.constraint().chain((k == last).then_some(ts.bad[0])) {
            let x = cone.symbol((k, c));
            cone.sat.add_clause(&[x]);
            roots.push((k, c));
        }
    }
    let mut batch = roots.clone();
    for round in 1..=32 {
        if stop() {
            return None;
        }
        cone.expand(batch)?;
        if stop() || !cone.sat.solve_limited(&[], 1024)? {
            return None;
        }
        batch = cone.discrepancies(&roots, round)?;
        if batch.is_empty() {
            let initial = ts
                .latch()
                .map(|v| u64::from(cone.model((0, v.lit()))))
                .collect::<Vec<_>>();
            let inputs = (0..=last)
                .map(|k| {
                    ts.input()
                        .map(|v| u64::from(cone.model((k, v.lit()))))
                        .collect::<Vec<_>>()
                })
                .collect::<Vec<_>>();
            log::debug!(
                "pipeline refinement used {} gates in {} SAT calls",
                cone.definitions,
                round
            );
            return Simulation::new(ts).replay(&initial, &inputs, 1);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn refining_a_partial_chain_requires_real_inputs() {
        let mut ts = Transys::new();
        let input = ts.new_var();
        ts.add_input(input);
        let mut x = input.lit();
        // The first expansion stops before reaching the constrained leaf.
        for _ in 0..144 {
            let extra = ts.new_var();
            ts.add_input(extra);
            x = ts.rel.new_and([x, extra.lit()]);
        }
        ts.bad.push(x);
        ts.constraint.push(!input.lit());
        let mut cone = Cone::new(&ts, 0).unwrap();
        let roots = [(0, x), (0, !input.lit())];
        for &p in &roots {
            let l = cone.symbol(p);
            cone.sat.add_clause(&[l]);
        }
        cone.expand(roots.to_vec()).unwrap();
        assert_eq!(cone.sat.solve_limited(&[], 1024), Some(true));
        assert!(!cone.discrepancies(&roots, 1).unwrap().is_empty());
        assert!(search(&ts, 0, || false).is_none());
        ts.constraint.clear();
        let path = search(&ts, 0, || false).unwrap();
        assert_eq!(path.replay_complete(&ts, true), Some(0));
    }

    #[test]
    fn signed_aliases_use_the_right_reset_and_input_cycle() {
        let mut ts = Transys::new();
        let input = ts.new_var();
        let a = ts.new_var();
        let b = ts.new_var();
        let c = ts.new_var();
        ts.add_input(input);
        ts.add_latch(a, Some(Lit::TRUE), !input.lit());
        ts.add_latch(b, Some(Lit::FALSE), !a.lit());
        ts.add_latch(c, None, c.lit());
        ts.bad
            .push(ts.rel.new_and([b.lit(), !input.lit(), c.lit()]));
        assert!(search(&ts, 1, || false).is_none());
        let path = search(&ts, 2, || false).unwrap();
        assert_eq!(path.len(), 3);
        assert_eq!(path.replay_complete(&ts, true), Some(0));
        assert!(search(&ts, 2, || true).is_none());
        ts.constraint.push(!input.lit());
        assert!(search(&ts, 2, || false).is_none());
    }
}
