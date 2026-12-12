//! Preserve correlations spanning several phases. Auxiliary latches sample
//! only the inputs and entry state needed to predict live data registers.
//! Idle cycles overwrite the samples, so the last idle state is unconstrained.
mod shared;
use super::{BlProof, Builder, GHashMap, Lit, Ring, Satif, Transys, TransysIf, Var, get};
use rand::{RngExt, SeedableRng, rngs::SmallRng};

pub(super) struct Phase {
    pub(super) state: Vec<Var>,
    inputs: Vec<Var>,
    fixed: Vec<Lit>,
    logic: Vec<Var>,
}

impl Phase {
    pub(super) fn eval(
        &self,
        ts: &Transys,
        builder: &mut Builder,
        out: &mut super::DagCnf,
        map: &mut [Lit],
    ) -> Option<()> {
        for &l in &self.fixed {
            map[usize::from(l.var())] = Lit::constant(l.polarity());
        }
        builder.eval(&ts.rel, out, map, &self.logic)
    }
}

impl Ring {
    // Propagate relevance backwards after fixing the control bits. A register
    // outside the cone can take either value in the invariant.
    pub(super) fn phases(
        &self,
        ts: &Transys,
        gates: &[Var],
        stop: &impl Fn() -> bool,
    ) -> Option<Vec<Phase>> {
        let mut phases: Vec<Phase> = vec![];
        for k in (0..self.len()).rev() {
            if stop() {
                return None;
            }
            let mut map: Vec<_> = (0..ts.rel.num_var()).map(|i| Var::new(i).lit()).collect();
            for x in self.mode(k) {
                map[usize::from(x.var())] = Lit::constant(x.polarity());
            }
            if k != 0 {
                map[usize::from(self.ready)] = Lit::TRUE;
            }
            // Propagate constants before slicing. Unknown leaves are
            // represented by their own variables. Under the functional
            // gate check in Ring::prove, the positive clauses define the
            // output as an OR of products of negated input literals.
            for &v in gates {
                let mut value = Lit::FALSE;
                for c in &ts.rel[v] {
                    let (&out, args) = c.as_slice().split_last()?;
                    if !out.polarity() {
                        continue;
                    }
                    let mut product = Lit::TRUE;
                    for &x in args {
                        match get(&map, x).try_constant() {
                            Some(true) => {
                                product = Lit::FALSE;
                                break;
                            }
                            Some(false) => {}
                            None => product = v.lit(),
                        }
                    }
                    if product == Lit::TRUE {
                        value = Lit::TRUE;
                        break;
                    }
                    if product != Lit::FALSE {
                        value = v.lit();
                    }
                }
                map[usize::from(v)] = value;
            }
            let mut cone = vec![false; map.len()];
            cone[usize::from(ts.bad[0].var())] = true;
            if let Some(next) = phases.last() {
                for &v in &next.state {
                    cone[usize::from(ts.next(v.lit()).var())] = true;
                }
            }
            let mut logic = vec![];
            let mut fixed = vec![];
            for &v in gates.iter().rev() {
                let i = usize::from(v);
                if !cone[i] {
                    continue;
                }
                if let Some(value) = map[i].try_constant() {
                    fixed.push(v.lit().not_if(!value));
                } else {
                    logic.push(v);
                    // A disabled product needs only its controlling
                    // constant. Do not sample dead inputs from other factors.
                    for c in &ts.rel[v] {
                        let (&out, args) = c.as_slice().split_last()?;
                        if !out.polarity() {
                            continue;
                        }
                        if let Some(x) = args.iter().find(|&&x| get(&map, x) == Lit::TRUE) {
                            cone[usize::from(x.var())] = true;
                        } else {
                            for &x in args {
                                cone[usize::from(x.var())] = true;
                            }
                        }
                    }
                }
            }
            logic.reverse();
            let state = self
                .data
                .iter()
                .copied()
                .chain([self.ready])
                .filter(|v| cone[usize::from(*v)])
                .collect();
            let inputs = ts.input().filter(|v| cone[usize::from(*v)]).collect();
            phases.push(Phase {
                state,
                inputs,
                fixed,
                logic,
            });
        }
        phases.reverse();
        Some(phases)
    }

    pub(super) fn history(
        &self,
        ts: &Transys,
        phases: &[Phase],
        stop: &impl Fn() -> bool,
    ) -> Option<BlProof> {
        let mut proof = ts.clone();
        let mut map = vec![Lit::FALSE; ts.rel.num_var()];
        let mut builder = Builder::default();
        let mut regions = vec![];
        let mut bads = vec![];
        for (k, p) in phases.iter().enumerate() {
            if stop() {
                return None;
            }
            let mut mode = self.mode(k);
            for &l in &mode {
                map[usize::from(l.var())] = Lit::constant(l.polarity());
            }
            if k > 0 {
                mode.push(self.ready.lit());
                map[usize::from(self.ready)] = Lit::TRUE;
            }
            let active = proof.rel.new_and(mode);
            let mut facts = vec![active];
            if k > 0 {
                for &v in &p.state {
                    facts.push(proof.rel.new_xnor(v.lit(), map[usize::from(v)]));
                }
            }
            regions.push(proof.rel.new_and(facts));
            for &v in p.inputs.iter().chain(p.state.iter().filter(|_| k == 0)) {
                let sampled = proof.new_var();
                let set = proof.rel.new_and([active, v.lit()]);
                let hold = proof.rel.new_and([!active, sampled.lit()]);
                let next = proof.rel.new_or([set, hold]);
                proof.add_latch(sampled, None, next);
                map[usize::from(v)] = sampled.lit();
            }
            p.eval(ts, &mut builder, &mut proof.rel, &mut map)?;
            let bad = get(&map, ts.bad[0]);
            if bad != Lit::FALSE {
                bads.push(bad);
            }
            if let Some(next) = phases.get(k + 1) {
                let values: Vec<_> = next
                    .state
                    .iter()
                    .map(|v| get(&map, ts.next(v.lit())))
                    .collect();
                for (&v, x) in next.state.iter().zip(values) {
                    map[usize::from(v)] = x;
                }
            }
        }
        let invariant = proof.rel.new_or(regions);
        proof.bad[0] = proof.rel.new_or(bads);
        if !sweep(&aig::Aig::from(&proof), stop) {
            return None;
        }
        proof.bad[0] = proof.rel.new_or([ts.bad[0], !invariant]);
        Some(BlProof::new(proof))
    }
}

// Replay up to 64 separating assignments on the reduced circuit. A
// partial SAT model can be completed arbitrarily here. A differing
// signature only prevents a merge, it can never justify one.
struct Examples {
    leaves: Vec<(Lit, u64)>,
    gates: Vec<(Lit, Lit, Lit)>,
    values: Vec<u64>,
    pending: usize,
}

impl Examples {
    fn new() -> Self {
        Self {
            leaves: vec![],
            gates: vec![],
            values: vec![0],
            pending: 0,
        }
    }

    fn read(&self, x: Lit) -> u64 {
        let v = self.values[usize::from(x.var())];
        if x.polarity() { v } else { !v }
    }

    fn add_leaf(&mut self, x: Lit) {
        debug_assert_eq!(self.values.len(), usize::from(x.var()));
        self.leaves.push((x, 0));
        self.values.push(0);
    }

    fn add_gate(&mut self, x: Lit, a: Lit, b: Lit) {
        debug_assert_eq!(self.values.len(), usize::from(x.var()));
        self.gates.push((x, a, b));
        self.values.push(self.read(a) & self.read(b));
    }

    fn record(&mut self, solver: &impl Satif) {
        for (x, word) in &mut self.leaves {
            *word = (*word << 1) | u64::from(solver.sat_value(*x).unwrap_or(false));
        }
        self.pending += 1;
        if self.pending == 16 {
            self.pending = 0;
            for &(x, word) in &self.leaves {
                self.values[usize::from(x.var())] = word;
            }
            for &(x, a, b) in &self.gates {
                self.values[usize::from(x.var())] = self.read(a) & self.read(b);
            }
        }
    }
}

// A random signature only nominates a replacement. Every nonstructural
// replacement must pass both implications in the incremental solver
// or match exactly under all assignments to a shared logic cut.
fn sweep(aig: &aig::Aig, stop: &impl Fn() -> bool) -> bool {
    let root = aig.bads[0];
    let n = aig.nodes.len();
    let mut live = vec![false; n];
    live[usize::from(root.var())] = true;
    for i in (1..n).rev() {
        if live[i] && aig[i].is_and() {
            let (a, b) = aig[i].fanin();
            live[usize::from(a.var())] = true;
            live[usize::from(b.var())] = true;
        }
    }
    let mut solver = cadical::CaDiCaL::new();
    solver.new_var_to(Var::CONST);
    solver.add_clause(&[Lit::TRUE]);
    let mut rng = SmallRng::seed_from_u64(985);
    let mut rep = vec![Lit::FALSE; n];
    let mut bits = vec![[0u64; 16]];
    let mut signs = GHashMap::default();
    let mut examples = Examples::new();
    signs.insert(bits[0], Lit::FALSE);
    let mut attempts = 0;
    let mut shared = shared::Sweep::default();
    let mut collisions = GHashMap::default();
    let mut ands = GHashMap::default();
    for i in 1..n {
        if !live[i] {
            continue;
        }
        if stop() {
            return false;
        }
        if aig[i].is_leaf() {
            let x = solver.new_var().lit();
            rep[i] = x;
            examples.add_leaf(x);
            let v = rng.random();
            bits.push(v);
            signs.insert(v, x);
            continue;
        }
        let (a, b) = aig[i].fanin();
        let (mut a, mut b) = (get(&rep, a), get(&rep, b));
        if a > b {
            std::mem::swap(&mut a, &mut b);
        }
        if a == Lit::FALSE || b == Lit::FALSE || a == !b {
            continue;
        }
        if a == Lit::TRUE || a == b {
            rep[i] = b;
            continue;
        }
        if b == Lit::TRUE {
            rep[i] = a;
            continue;
        }
        if let Some(&x) = ands.get(&(a, b)) {
            rep[i] = x;
            continue;
        }
        let val = |x: Lit, k: usize| {
            let v = bits[usize::from(x.var())][k];
            if x.polarity() { v } else { !v }
        };
        let sig = std::array::from_fn(|k| val(a, k) & val(b, k));
        bits.push(sig);
        let x = solver.new_var().lit();
        solver.add_clause(&[!x, a]);
        solver.add_clause(&[!x, b]);
        solver.add_clause(&[x, !a, !b]);
        examples.add_gate(x, a, b);
        // Rare signals often share a simulation signature. Limit how
        // much effort goes into disproving those accidental matches.
        let key = if sig[0] & 1 == 0 {
            sig
        } else {
            sig.map(|b| !b)
        };
        let count = collisions.entry(key).or_insert(0);
        *count += 1;
        let candidate = signs
            .get(&sig)
            .copied()
            .or_else(|| signs.get(&sig.map(|v| !v)).map(|&x| !x));
        let equivalent = candidate.filter(|&y| {
            if *count > 8 || attempts >= 12000 || examples.read(x) != examples.read(y) {
                return false;
            }
            attempts += 1;
            for pair in [[y, !x], [!y, x]] {
                match solver.solve_limited(&pair, 25) {
                    Some(false) => (),
                    Some(true) => {
                        examples.record(&solver);
                        return false;
                    }
                    None => return shared.equivalent(&examples.gates, x, y, stop),
                }
            }
            true
        });
        if let Some(y) = equivalent {
            solver.add_clause(&[x, !y]);
            solver.add_clause(&[!x, y]);
        }
        rep[i] = equivalent.unwrap_or_else(|| {
            signs.insert(sig, x);
            x
        });
        ands.insert((a, b), rep[i]);
    }
    get(&rep, root) == Lit::FALSE
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::transys::unroll::TransysUnroll;

    #[test]
    fn preserve_nonlinear_relations_after_arbitrary_idle_cycles() {
        let mut ts = Transys::new();
        let r = ts.new_var();
        ts.add_latch(r, Some(Lit::FALSE), Lit::TRUE);
        let a = ts.new_var();
        let b = ts.new_var();
        for v in [a, b] {
            ts.add_input(v);
        }
        let mut last = Lit::FALSE;
        for _ in 0..2 {
            let done = ts.new_var();
            let middle = ts.new_var();
            let start = ts.new_var();
            let enter = ts.rel.new_and([start.lit(), a.lit()]);
            let wait = ts.rel.new_and([start.lit(), !a.lit()]);
            let reset = ts.rel.new_or([done.lit(), wait]);
            ts.add_latch(done, Some(Lit::FALSE), middle.lit());
            ts.add_latch(middle, Some(Lit::FALSE), enter);
            ts.add_latch(start, Some(Lit::TRUE), reset);
            last = done.lit();
        }
        let initial = ts.new_var();
        let prev = ts.new_var();
        let x = ts.new_var();
        let y = ts.new_var();
        let z = ts.new_var();
        ts.add_latch(initial, None, !initial.lit());
        ts.add_latch(prev, None, initial.lit());
        ts.add_latch(x, None, prev.lit());
        ts.add_latch(y, None, b.lit());
        let product = ts.rel.new_and([prev.lit(), b.lit()]);
        ts.add_latch(z, None, product);
        let xy = ts.rel.new_and([x.lit(), y.lit()]);
        let ok = ts.rel.new_xnor(xy, z.lit());
        ts.bad.push(ts.rel.new_and([last, !ok]));
        let ring = Ring::find(&ts).unwrap();
        let gates: Vec<_> = ts
            .rel
            .iter()
            .skip(1)
            .filter_map(|(v, cs)| (!cs.is_empty()).then_some(v))
            .collect();
        let phases = ring.phases(&ts, &gates, &|| false).unwrap();
        assert!(ring.aliases(&ts, &phases, &|| false).is_none());
        let proof = ring.history(&ts, &phases, &|| false).unwrap();
        let mut u = TransysUnroll::new(&proof.proof);
        u.unroll();
        let mut s = cadical::CaDiCaL::new();
        u.load_trans(&mut s, 0, true);
        u.load_trans(&mut s, 1, true);
        let bad = proof.bad[0];
        assert!(!s.solve(&[!bad, u.lit_next(bad, 1)]));
        proof.load_init(&mut s);
        assert!(!s.solve(&[bad]));
        ts.next.insert(z, !product);
        let phases = ring.phases(&ts, &gates, &|| false).unwrap();
        assert!(ring.history(&ts, &phases, &|| false).is_none());
    }

    #[test]
    fn replay_counterexamples_on_old_and_new_gates() {
        let mut batch = Examples::new();
        let mut solver = cadical::CaDiCaL::new();
        solver.new_var_to(Var::CONST);
        solver.add_clause(&[Lit::TRUE]);
        let a = solver.new_var().lit();
        let b = solver.new_var().lit();
        batch.add_leaf(a);
        batch.add_leaf(b);
        let x = solver.new_var().lit();
        batch.add_gate(x, a, !b);
        for i in 0..80 {
            assert!(solver.solve(&[a.not_if(i % 2 == 0), b.not_if(i % 4 < 2)]));
            batch.record(&solver);
        }
        assert_eq!(batch.read(x), 0x4444_4444_4444_4444);
        let y = solver.new_var().lit();
        batch.add_gate(y, a, !x);
        assert_eq!(batch.read(y), 0x1111_1111_1111_1111);
        assert_eq!(batch.read(Lit::TRUE), u64::MAX);
    }

    #[test]
    fn sweep_only_merges_proved_equivalences() {
        let mut ts = Transys::new();
        let a = ts.new_var();
        let b = ts.new_var();
        let c = ts.new_var();
        for v in [a, b, c] {
            ts.add_input(v);
        }
        let bc = ts.rel.new_or([b.lit(), c.lit()]);
        let left = ts.rel.new_and([a.lit(), bc]);
        let ab = ts.rel.new_and([a.lit(), b.lit()]);
        let ac = ts.rel.new_and([a.lit(), c.lit()]);
        let right = ts.rel.new_or([ab, ac]);
        ts.bad.push(!ts.rel.new_xnor(left, right));
        assert!(sweep(&aig::Aig::from(&ts), &|| false));
        assert!(!sweep(&aig::Aig::from(&ts), &|| true));
        ts.bad[0] = !ts.rel.new_xnor(left, ab);
        assert!(!sweep(&aig::Aig::from(&ts), &|| false));
    }
}
