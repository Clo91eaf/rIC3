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

    // Estimate which data bits affect bad in the next few cycles with
    // reset inactive. The horizon has no bearing on proof depth. Every
    // forgotten bit ranges over both values during closure checking.
    fn relevant(&mut self, state: &[i8], reset: &(Var, i8, Cube)) -> u128 {
        self.values[usize::from(reset.0)] = -reset.1;
        let mut data = 0;
        for (i, v) in self.ts.latch().enumerate() {
            let k = usize::from(v);
            if reset.2[i] == 0 {
                self.values[k] = 0;
                self.deps[k] = 1 << data;
                data += 1;
            } else {
                self.values[k] = state[i];
                self.deps[k] = 0;
            }
        }
        let mut needed = 0;
        for _ in 0..6 {
            self.eval();
            needed |= self.deps[usize::from(self.ts.bad[0].var())];
            let next = self.next();
            let deps: Vec<_> = self
                .ts
                .latch()
                .map(|v| self.deps[usize::from(self.ts.next(v.lit()).var())])
                .collect();
            for (i, v) in self.ts.latch().enumerate() {
                self.values[usize::from(v)] = next[i];
                self.deps[usize::from(v)] = deps[i];
            }
        }
        needed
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
        let before = states.len();
        let mut todo = vec![(0u128, 0u128)];
        while let Some((fixed, bits)) = todo.pop() {
            steps += 1;
            // Many distinct input assignments can lead to the same
            // projected state. Cut off a wide split only if it discovers
            // few successors. A productive split may still close quickly.
            if steps > MAX_STEPS
                || (steps - start > 512 && fixed.count_ones() > 16 && states.len() - before < 16)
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
            let mut live = *cache
                .entry(key)
                .or_insert_with(|| lookahead.relevant(&next, &reset));
            for (x, &c) in next.iter_mut().zip(&reset.2) {
                if c == 0 {
                    if live & 1 == 0 {
                        *x = 0;
                    }
                    live >>= 1;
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
            for v in ts.latch() {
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
