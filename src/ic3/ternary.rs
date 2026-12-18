//! Prove closure of a union of ternary cubes. Reset can discard a large
//! datapath in a single step. Track the control bits it forces and split
//! only the inputs still influencing the next state or the property.
use super::IC3;
use crate::{
    BlProof,
    transys::{Transys, TransysIf},
};
use giputils::hash::{GHashMap, GHashSet};
use logicrs::{Lit, LitVec, Var};

type Cube = Vec<i8>;
const MAX_CUBES: usize = 4096;
const MAX_STEPS: usize = 20_000;

struct Simulation<'a> {
    ts: &'a Transys,
    gates: Vec<Var>,
    values: Cube,
    deps: Vec<u128>,
}

impl<'a> Simulation<'a> {
    fn new(ts: &'a Transys) -> Option<Self> {
        let mut gates = vec![];
        for (v, cs) in ts.rel.iter().skip(1) {
            if cs.is_empty() {
                continue;
            }
            for c in cs {
                let (&out, args) = c.as_slice().split_last()?;
                if out.var() != v || args.iter().any(|l| l.var() >= v) {
                    return None;
                }
            }
            gates.push(v);
        }
        let mut values = vec![0; ts.rel.num_var()];
        values[0] = -1;
        Some(Self {
            ts,
            gates,
            values,
            deps: vec![0; ts.rel.num_var()],
        })
    }

    fn value(&self, l: Lit) -> i8 {
        let x = self.values[usize::from(l.var())];
        if l.polarity() { x } else { -x }
    }

    // A bit becomes known only when a defining clause forces its value.
    // Dependencies guide splitting only. Missing a dependency leaves a
    // wider cube that must itself be safe and closed.
    fn eval(&mut self) {
        for &v in &self.gates {
            let mut value = 0;
            let mut deps = 0;
            for c in &self.ts.rel[v] {
                let (&out, args) = c.as_slice().split_last().unwrap();
                if args.iter().all(|&l| self.value(l) < 0) {
                    value = if out.polarity() { 1 } else { -1 };
                    deps = 0;
                    break;
                }
                if !args.iter().any(|&l| self.value(l) > 0) {
                    for l in args {
                        deps |= self.deps[usize::from(l.var())];
                    }
                }
            }
            self.values[usize::from(v)] = value;
            self.deps[usize::from(v)] = deps;
        }
    }

    fn next(&self) -> Cube {
        self.ts
            .latch()
            .map(|v| self.value(self.ts.next(v.lit())))
            .collect()
    }

    // Try both phases of each input from a completely unknown state.
    fn reset(&mut self) -> Option<(Var, i8, Cube)> {
        let mut best = 0;
        let mut reset = None;
        for v in self.ts.input() {
            for bit in [-1, 1] {
                self.values[usize::from(v)] = bit;
                self.eval();
                let next = self.next();
                let n = next.iter().filter(|&&x| x != 0).count();
                if n > best {
                    best = n;
                    reset = Some((v, bit, next));
                }
            }
            self.values[usize::from(v)] = 0;
        }
        reset.filter(|(_, _, s)| best >= 2 && best < s.len() && s.len() - best <= 128)
    }

    // Start with the reset-controlled bits known in this cube. Retain
    // exactly those that survive repeated weakening with reset inactive.
    // E.g. a latched completion flag may stay set while a counter runs on.
    fn relevant(&mut self, state: &[i8], reset: &(Var, i8, Cube)) -> Vec<bool> {
        let ts = self.ts;
        self.values[usize::from(reset.0)] = -reset.1;
        for (i, v) in ts.latch().enumerate() {
            self.values[usize::from(v)] = if reset.2[i] == 0 { 0 } else { state[i] };
        }
        loop {
            self.eval();
            let mut changed = false;
            for v in ts.latch() {
                let old = self.values[usize::from(v)];
                if old != 0 && old != self.value(ts.next(v.lit())) {
                    self.values[usize::from(v)] = 0;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        // Trace bad through the residual logic, crossing a register by
        // following its driver. Keep the stable bits used to cut this cone.
        // This is only a projection hint. The main search checks each wider
        // cube under all inputs, including an arbitrary return to reset.
        let mut seen = vec![false; ts.rel.num_var()];
        let mut todo = vec![ts.bad[0].var()];
        while let Some(v) = todo.pop() {
            let i = usize::from(v);
            if seen[i] || self.values[i] != 0 {
                continue;
            }
            seen[i] = true;
            if ts.is_latch(v) {
                todo.push(ts.next(v.lit()).var());
            }
            for c in &ts.rel[v] {
                let (_, args) = c.as_slice().split_last().unwrap();
                if !args.iter().any(|&l| self.value(l) > 0) {
                    todo.extend(args.iter().map(|l| l.var()));
                }
            }
        }
        ts.latch()
            .map(|v| seen[usize::from(v)] || self.value(v.lit()) != 0)
            .collect()
    }
}

fn cover(ts: &Transys, interrupted: impl Fn() -> bool) -> Option<Vec<Cube>> {
    if ts.input.len() > 128 {
        return None;
    }
    let mut sim = Simulation::new(ts)?;
    let mut lookahead = Simulation::new(ts)?;
    let reset = sim.reset()?;
    let initial = ts
        .latch()
        .map(|v| match ts.init(v).and_then(|x| x.try_constant()) {
            Some(true) => 1,
            Some(false) => -1,
            None => 0,
        })
        .collect();
    let mut states = vec![initial, reset.2.clone()];
    let mut seen: GHashSet<_> = states.iter().cloned().collect();
    let mut cache = GHashMap::new();
    let mut steps = 0;
    let mut head = 0;
    while head < states.len() {
        for (v, &bit) in ts.latch().zip(&states[head]) {
            sim.values[usize::from(v)] = bit;
        }
        head += 1;
        let start = steps;
        let mut todo = vec![(0u128, 0u128)];
        while let Some((fixed, bits)) = todo.pop() {
            steps += 1;
            // A single deep input tree can exhaust the whole cover budget
            // before any of its successors have been checked for closure.
            if steps > MAX_STEPS
                || (steps - start > 512 && fixed.count_ones() > 16)
                || interrupted()
            {
                return None;
            }
            for (i, v) in ts.input().enumerate() {
                let m = 1u128 << i;
                sim.values[usize::from(v)] = if fixed & m == 0 {
                    0
                } else if bits & m == 0 {
                    -1
                } else {
                    1
                };
                sim.deps[usize::from(v)] = m & !fixed;
            }
            sim.eval();
            if ts.constraint().any(|l| sim.value(l) < 0) {
                continue;
            }
            let bad = ts.bad[0];
            if sim.value(bad) > 0 {
                return None;
            }
            let mut next = sim.next();
            let key: Cube = next
                .iter()
                .zip(&reset.2)
                .filter_map(|(&x, &c)| (c != 0).then_some(x))
                .collect();
            if cache.len() > 128 {
                return None;
            }
            let live = cache
                .entry(key)
                .or_insert_with(|| lookahead.relevant(&next, &reset));
            for (i, x) in next.iter_mut().enumerate() {
                if !live[i] {
                    *x = 0;
                }
            }
            if sim.value(bad) < 0
                && (seen.contains(&next)
                    || reset.2.iter().zip(&next).all(|(&c, &x)| c == 0 || c == x))
            {
                continue;
            }
            let mut mask = sim.deps[usize::from(bad.var())];
            let mut shared = 0;
            for (i, v) in ts.latch().enumerate() {
                if !live[i] {
                    continue;
                }
                let d = sim.deps[usize::from(ts.next(v.lit()).var())];
                shared |= mask & d;
                mask |= d;
            }
            if mask != 0 {
                let split = if shared != 0 { shared } else { mask };
                let bit = split & split.wrapping_neg();
                todo.push((fixed | bit, bits | bit));
                todo.push((fixed | bit, bits));
                continue;
            }
            if sim.value(bad) == 0 || states.len() >= MAX_CUBES {
                return None;
            }
            seen.insert(next.clone());
            states.push(next);
        }
    }
    Some(states)
}

// Factor literals common to each group before splitting it. Unknown
// entries impose no condition. Each branch covers a disjoint slice of
// the cube list, even though the represented states may overlap.
fn encode(ts: &mut Transys, states: &mut [Cube], columns: &[usize]) -> Lit {
    let mut terms = LitVec::new();
    let mut varying = vec![];
    let mut split = None;
    for &col in columns {
        let first = states[0][col];
        if states.iter().all(|row| row[col] == first) {
            if first != 0 {
                terms.push(ts.latch[col].lit().not_if(first < 0));
            }
        } else {
            let count = states.iter().filter(|row| row[col] == first).count();
            let score = count.min(states.len() - count);
            split = split.max(Some((score, col)));
            varying.push(col);
        }
    }
    if let Some((_, col)) = split {
        let first = states[0][col];
        states.sort_unstable_by_key(|s| s[col] != first);
        let cut = states.partition_point(|s| s[col] == first);
        let (left, right) = states.split_at_mut(cut);
        let a = encode(ts, left, &varying);
        let b = encode(ts, right, &varying);
        terms.push(ts.rel.new_or([a, b]));
    }
    ts.rel.new_and(terms)
}

impl IC3 {
    pub(super) fn ternary_proof(&self) -> Option<BlProof> {
        let ts = &self.ots;
        if !self.cfg.adaptive
            || !(16..=256).contains(&ts.latch.len())
            || ts.init.len() >= ts.latch.len()
            // Without input constraints a wide, directly driven state
            // leaves a large number of independent splits after reset.
            || (ts.constraint.is_empty() && ts.input.len()>=ts.latch.len()
                && super::guided::validity_bit(ts).is_some())
            || ts.rel.num_var() > 3000
            || ts.bad.len() != 1
        {
            return None;
        }
        let mut states = cover(ts, || self.is_interrupted())?;
        log::info!("IC3 proved a ternary cover of {} cubes", states.len());
        let mut proof = ts.clone();
        let cols: Vec<_> = (0..ts.latch.len()).collect();
        let inv = encode(&mut proof, &mut states, &cols);
        proof.bad = LitVec::from(proof.rel.new_or([!inv, ts.bad[0]]));
        Some(BlProof::new(proof))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pair(invert: bool) -> Transys {
        let mut ts = Transys::new();
        let reset = ts.new_var();
        let data = ts.new_var();
        ts.add_input(reset);
        ts.add_input(data);
        let x = ts.new_var();
        let y = ts.new_var();
        let z = ts.new_var();
        let a = ts.rel.new_and([!reset.lit(), data.lit()]);
        let b = ts.rel.new_and([!reset.lit(), data.lit().not_if(invert)]);
        ts.add_latch(x, Some(Lit::FALSE), a);
        ts.add_latch(y, Some(Lit::FALSE), b);
        ts.add_latch(z, None, z.lit());
        ts.bad.push(ts.rel.new_xor(x.lit(), y.lit()));
        ts
    }

    #[test]
    fn projection_follows_delayed_data_until_the_result_is_latched() {
        let mut ts = Transys::new();
        let reset = ts.new_var();
        let trigger = ts.new_var();
        let data = ts.new_var();
        for input in [reset, trigger, data] {
            ts.add_input(input);
        }
        let done = ts.new_var();
        let phase = ts.new_var();
        let saved = ts.new_var();
        let delay = [(); 8].map(|_| ts.new_var());
        let complete = ts.rel.new_or([done.lit(), trigger.lit()]);
        let next_done = ts.rel.new_and([!reset.lit(), complete]);
        let toggle = ts.rel.new_and([!reset.lit(), !phase.lit()]);
        let result = ts.rel.new_ite(done.lit(), saved.lit(), delay[7].lit());
        ts.add_latch(done, Some(Lit::FALSE), next_done);
        ts.add_latch(phase, Some(Lit::FALSE), toggle);
        ts.add_latch(saved, None, result);
        let mut driver = data.lit();
        for v in delay {
            ts.add_latch(v, None, driver);
            driver = v.lit();
        }
        ts.bad.push(ts.rel.new_and([done.lit(), saved.lit()]));

        let mut sim = Simulation::new(&ts).unwrap();
        let reset = sim.reset().unwrap();
        let mut state = reset.2.clone();
        let live = sim.relevant(&state, &reset);
        assert!(live[0] && !live[1] && live[2]);
        assert!(live[3..].iter().all(|&x| x));
        state[0] = 1;
        let live = sim.relevant(&state, &reset);
        assert!(live[0] && !live[1] && live[2]);
        assert!(live[3..].iter().all(|&x| !x));
    }

    #[test]
    fn projection_must_still_check_a_return_to_reset() {
        let mut ts = pair(false);
        let reset = ts.input[0].lit();
        let x = ts.latch[0].lit();
        // The initial and reset cubes have x low. A non-reset step can
        // load a one, making the property fail only when reset returns.
        ts.bad[0] = ts.rel.new_and([reset, x]);
        assert!(cover(&ts, || false).is_none());
        ts.constraint.push(!reset);
        assert!(cover(&ts, || false).is_some());
    }

    #[test]
    fn cover_splits_shared_inputs_and_checks_every_branch() {
        let mut ts = pair(false);
        let cubes = cover(&ts, || false).unwrap();
        assert!(cubes.contains(&vec![1, 1, 0]));
        assert!(cubes.iter().all(|s| s[0] == s[1] && s[0] != 0));
        assert!(cover(&ts, || true).is_none());
        ts.bad[0] = ts.latch[2].lit();
        assert!(cover(&ts, || false).is_none());
        assert!(cover(&pair(true), || false).is_none());
    }

    #[test]
    fn cover_excludes_only_impossible_branches() {
        let mut ts = pair(true);
        ts.constraint.push(ts.input[0].lit());
        assert!(cover(&ts, || false).is_some());
        ts.constraint[0] = ts.input[1].lit();
        assert!(cover(&ts, || false).is_none());
    }

    #[test]
    fn factored_cover_preserves_dont_cares_and_overlap() {
        use logicrs::satif::Satif;
        let mut ts = pair(false);
        let mut cubes = vec![vec![0, 1, 1], vec![1, 0, -1], vec![-1, 1, 0]];
        let inv = encode(&mut ts, &mut cubes, &[0, 1, 2]);
        let mut solver = cadical::CaDiCaL::new();
        ts.load_trans(&mut solver, false);
        for i in 0..8 {
            let mut state: Vec<_> = ts
                .latch()
                .enumerate()
                .map(|(j, v)| v.lit().not_if(i & (1 << j) == 0))
                .collect();
            let expected = cubes.iter().any(|cube| {
                cube.iter()
                    .zip(&state)
                    .all(|(&x, l)| x == 0 || (x > 0) == l.polarity())
            });
            state.push(inv.not_if(!expected));
            assert!(solver.solve(&state));
            *state.last_mut().unwrap() = inv.not_if(expected);
            assert!(!solver.solve(&state));
        }
    }
}
