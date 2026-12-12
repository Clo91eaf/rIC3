//! Bounded exploration of small reachable sets on large logic cones.
//! A fully known state often fixes every successor bit. Only unresolved
//! bits need a SAT solver. This search never uses sampled inputs.
use super::IC3;
use crate::{
    BlProof,
    transys::{Transys, TransysIf},
};
use giputils::hash::GHashSet;
use logicrs::{Lit, LitVec, satif::Satif};

const MAX_STATES: usize = 2048;
const MAX_QUERIES: usize = 512;

pub(super) fn eligible(ts: &Transys) -> bool {
    let n = ts.latch.len();
    (16..=512).contains(&n)
        && ts.input.len() <= 64
        && ts.init.len() >= n
        && ts.rel.num_var() > 32 * n
        && ts.rel.num_var() <= 100_000
}

// Small input alphabets often yield just a few successors per state,
// even when the datapath has several dozen bits. Keep the normal IC3
// preprocessing for these circuits in case enumeration runs out of fuel.
pub(super) fn compact(ts: &Transys) -> bool {
    ts.input.len() <= 4
        && (16..=128).contains(&ts.latch.len())
        && ts.init.len() == ts.latch.len()
        && ts.rel.num_var() <= 2048
}

// Evaluate every input combination for each queued state. A lane is a
// concrete (state, input) pair. A positive or negative mask is set only by
// an explicit unit implication in that lane. In particular, a missing gate
// definition cannot turn an unknown value into a proof of safety.
fn compact_states(ts: &Transys, stop: impl Fn() -> bool) -> Option<Vec<Vec<Lit>>> {
    let inputs = 1usize << ts.input.len();
    let mut initial = 0u128;
    for (i, v) in ts.latch().enumerate() {
        initial |= u128::from(ts.init(v)?.try_constant()?) << i;
    }
    let mut queue = vec![initial];
    let mut seen = GHashSet::default();
    seen.insert(initial);
    let mut forced = vec![0u64; 2 * ts.rel.num_var()];
    let index = |l: Lit| 2 * usize::from(l.var()) + usize::from(l.polarity());
    let mut gates = vec![];
    for (v, clauses) in ts.rel.iter().skip(1) {
        for clause in clauses {
            let (&out, args) = clause.as_slice().split_last()?;
            if out.var() != v {
                return None;
            }
            gates.push((out, args));
        }
    }
    let mut at = 0;
    while at < queue.len() {
        if stop() {
            return None;
        }
        let end = (at + 64 / inputs).min(queue.len());
        let active = u64::MAX >> (64 - (end - at) * inputs);
        forced.fill(0);
        forced[index(Lit::TRUE)] = !0;
        // Repeat the entire truth table in each group of input lanes.
        for (j, v) in ts.input().enumerate() {
            let half = 1usize << j;
            let low = u64::MAX / ((1u64 << half) + 1);
            forced[index(v.lit())] = !low;
            forced[index(!v.lit())] = low;
        }
        for (i, v) in ts.latch().enumerate() {
            let mut ones = 0;
            for (slot, state) in queue[at..end].iter().enumerate() {
                if state >> i & 1 != 0 {
                    ones |= ((1u64 << inputs) - 1) << (slot * inputs);
                }
            }
            forced[index(v.lit())] = ones;
            forced[index(!v.lit())] = !ones;
        }
        at = end;
        for &(out, args) in &gates {
            let mask = args.iter().fold(active, |a, &l| a & forced[index(!l)]);
            forced[index(out)] |= mask;
        }
        // An unresolved constraint can only add extra successors. Require
        // safety and a complete successor for every possibly legal lane.
        let mut legal = ts.constraint().fold(active, |a, l| a & !forced[index(!l)]);
        if legal & !forced[index(!ts.bad[0])] != 0 {
            return None;
        }
        let mut successors = [0u128; 64];
        for (i, v) in ts.latch().enumerate() {
            let l = ts.next(v.lit());
            let mut ones = forced[index(l)] & legal;
            if (ones ^ (forced[index(!l)] & legal)) != legal {
                return None;
            }
            while ones != 0 {
                successors[ones.trailing_zeros() as usize] |= 1u128 << i;
                ones &= ones - 1;
            }
        }
        while legal != 0 {
            let state = successors[legal.trailing_zeros() as usize];
            legal &= legal - 1;
            if seen.insert(state) {
                if queue.len() == MAX_STATES {
                    return None;
                }
                queue.push(state);
            }
        }
    }
    Some(
        queue
            .into_iter()
            .map(|state| {
                ts.latch()
                    .enumerate()
                    .map(|(i, v)| v.lit().not_if(state >> i & 1 == 0))
                    .collect()
            })
            .collect(),
    )
}

fn value(values: &[i8], l: Lit) -> i8 {
    let bit = values[usize::from(l.var())];
    if l.polarity() { bit } else { -bit }
}

impl IC3 {
    pub(super) fn reachable_states(&self) -> Option<Vec<Vec<Lit>>> {
        let ts = &self.ots;
        if compact(ts) {
            return compact_states(ts, || self.is_interrupted());
        }
        let initial = ts
            .latch()
            .map(|v| Some(v.lit().not_if(!ts.init(v)?.try_constant()?)))
            .collect::<Option<Vec<_>>>()?;
        let mut seen = GHashSet::new();
        seen.insert(initial.clone());
        let mut states = vec![initial];
        let mut at = 0;
        let mut budget = MAX_QUERIES;
        let mut values = vec![0i8; ts.rel.num_var()];
        let gates: Vec<_> = ts
            .rel
            .iter()
            .skip(1)
            .filter(|(_, cs)| !cs.is_empty())
            .collect();
        while at < states.len() {
            if self.is_interrupted() || states.len() > MAX_STATES {
                return None;
            }
            values.fill(0);
            values[0] = -1;
            for &l in &states[at] {
                values[usize::from(l.var())] = if l.polarity() { 1 } else { -1 };
            }
            at += 1;
            // Only propagate a value forced by a unit clause. Unknown
            // inputs must remain unknown across this entire pass.
            for &(v, clauses) in &gates {
                for c in clauses {
                    let (&out, args) = c.as_slice().split_last()?;
                    if out.var() == v && args.iter().all(|&l| value(&values, l) < 0) {
                        values[usize::from(v)] = if out.polarity() { 1 } else { -1 };
                        break;
                    }
                }
            }
            if ts.constraint().any(|l| value(&values, l) < 0) {
                continue;
            }
            let bad = ts.bad[0];
            if value(&values, bad) > 0 {
                return None;
            }
            let mut next = Vec::with_capacity(ts.latch.len());
            let mut unresolved = vec![];
            for v in ts.latch() {
                let l = ts.next(v.lit());
                let x = value(&values, l);
                if x == 0 {
                    unresolved.push((next.len(), l));
                }
                next.push(v.lit().not_if(x < 0));
            }
            if unresolved.is_empty() && value(&values, bad) < 0 {
                // If constraints are unresolved this may include an extra
                // successor. The resulting closed set is still sufficient.
                if seen.insert(next.clone()) {
                    states.push(next);
                }
                continue;
            }
            if unresolved.len() > 64 || budget == 0 {
                return None;
            }
            let mut solver = cadical::CaDiCaL::new();
            solver.new_var_to(ts.max_var());
            for clause in ts.trans() {
                if clause.iter().any(|&l| value(&values, l) > 0) {
                    continue;
                }
                let rest: LitVec = clause
                    .iter()
                    .copied()
                    .filter(|&l| value(&values, l) == 0)
                    .collect();
                solver.add_clause(&rest);
            }
            for l in ts.constraint().filter(|&c| value(&values, c) == 0) {
                solver.add_clause(&[l]);
            }
            if value(&values, bad) == 0 {
                budget -= 1;
                if solver.solve_limited(&[bad], 1000)? {
                    return None;
                }
            }
            // Project all legal inputs onto distinct successor assignments.
            // Blocking clauses are local to this state, after its safety check.
            loop {
                if self.is_interrupted() || budget == 0 {
                    return None;
                }
                budget -= 1;
                if !solver.solve_limited(&[], 1000)? {
                    break;
                }
                let mut block = LitVec::new();
                for &(idx, l) in &unresolved {
                    let bit = solver.sat_value(l)?;
                    next[idx] = next[idx].var().lit().not_if(!bit);
                    block.push(l.not_if(bit));
                }
                if seen.insert(next.clone()) {
                    states.push(next.clone());
                }
                if block.is_empty() {
                    break;
                }
                solver.add_clause(&block);
            }
        }
        Some(states)
    }

    pub(super) fn reachable_proof(&self, states: &[Vec<Lit>]) -> BlProof {
        let mut proof = self.ots.clone();
        let mut fixed = vec![];
        let mut varying = vec![];
        for (j, &l) in states[0].iter().enumerate() {
            if states.iter().all(|s| s[j] == l) {
                fixed.push(l);
            } else {
                varying.push(j);
            }
        }
        let mut cubes = Vec::with_capacity(states.len());
        for state in states {
            cubes.push(proof.rel.new_and(varying.iter().map(|&i| state[i])));
        }
        fixed.push(proof.rel.new_or(cubes));
        let inv = proof.rel.new_and(fixed);
        proof.bad = LitVec::from(proof.rel.new_or([!inv, proof.bad[0]]));
        BlProof { proof, prop: 0 }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn enumerate_all_four_bit_choices_and_exclude_illegal_paths() {
        let mut ts = Transys::new();
        let mut inputs = vec![];
        for _ in 0..4 {
            let v = ts.new_var();
            ts.add_input(v);
            inputs.push(v.lit());
        }
        for j in 0..128 {
            let v = ts.new_var();
            ts.add_latch(v, Some(Lit::FALSE), inputs[j % 4]);
        }
        let high = ts.rel.new_and(inputs.iter().copied());
        let last = ts.latch[127].lit();
        ts.bad.push(ts.rel.new_and([last, high]));
        assert!(compact(&ts));
        assert!(compact_states(&ts, || false).is_none());
        ts.constraint.push(!high);
        let states = compact_states(&ts, || false).unwrap();
        assert_eq!(states.len(), 15);
        assert!(states.iter().any(|q| q.contains(&last)));
        assert!(compact_states(&ts, || true).is_none());
        ts.constraint.clear();
        ts.bad[0] = Lit::FALSE;
        assert_eq!(compact_states(&ts, || false).unwrap().len(), 16);
    }

    #[test]
    fn unknown_gate_is_never_assumed_false() {
        let mut ts = Transys::new();
        let free = ts.new_var();
        for _ in 0..16 {
            let v = ts.new_var();
            ts.add_latch(v, Some(Lit::FALSE), v.lit());
        }
        ts.bad.push(free.lit());
        assert!(compact(&ts));
        assert!(compact_states(&ts, || false).is_none());
        ts.bad[0] = Lit::FALSE;
        ts.next.insert(ts.latch[0], free.lit());
        assert!(compact_states(&ts, || false).is_none());
    }
}
