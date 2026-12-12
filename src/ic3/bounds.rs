//! Infer guarded bounds on aligned words. Simulation only proposes predicates.
//! The proof is a subset closed under the dependencies of SAT induction queries.
mod delta;
mod product;

use super::{
    IC3,
    sim::{evaluate, read},
};
use crate::{
    BlProof,
    transys::{Transys, TransysIf, unroll::TransysUnroll},
};
use logicrs::{Lit, LitVec, satif::Satif};
use rand::{RngExt, SeedableRng, rngs::SmallRng};

impl IC3 {
    pub(super) fn bounds_proof(&self) -> Option<BlProof> {
        let ts = &self.ots;
        if !self.cfg.adaptive
            || !(32..=1024).contains(&ts.latch.len())
            || ts.rel.num_var() > 65_536
            || (ts.rel.num_var() > 15_000
                && (ts.init.len() != 2 || ts.input.len() <= 8 * ts.latch.len()))
            || ts.input.len() < 8
            || !ts.constraint.is_empty()
            || ts.bad.len() != 1
            || self.is_interrupted()
        {
            return None;
        }
        let mut proof = if ts.init.len() == 2 {
            ts.clone()
        } else {
            return self.aligned_bounds();
        };
        let candidates = delta::propose(&mut proof, || self.is_interrupted())?;
        self.close_bounds(proof, candidates)
    }

    fn aligned_bounds(&self) -> Option<BlProof> {
        let ts = &self.ots;
        let mode: Vec<_> = ts
            .latch()
            .enumerate()
            .filter_map(|(i, v)| ts.init(v).is_none().then_some(i))
            .collect();
        if !(1..=4).contains(&mode.len()) {
            return None;
        }
        let samples = sample(ts)?;
        let mut proof = ts.clone();
        let candidates = propose(&mut proof, &mode, &samples)?;
        self.close_bounds(proof, candidates)
    }

    fn close_bounds(&self, mut proof: Transys, candidates: Vec<Lit>) -> Option<BlProof> {
        let closed = inductive_subset(&proof, candidates, || self.is_interrupted())?;
        proof.bad = LitVec::from(!proof.rel.new_and(closed));
        Some(BlProof::new(proof))
    }
}

// Bias later runs toward sparse inputs. Avoid repeatedly overwriting
// initially free configuration bits through their direct input signals.
fn sample(ts: &Transys) -> Option<Vec<Vec<u64>>> {
    let mut rng = SmallRng::seed_from_u64(123456789);
    let mut rand = || rng.random::<u64>();
    let mut enabled = vec![false; ts.rel.num_var()];
    for l in ts.latch().filter(|&l| ts.init(l).is_none()) {
        for &v in ts.rel.dep(ts.next(l.lit()).var()) {
            enabled[usize::from(v)] = true;
        }
    }
    let mut gates = vec![];
    for (v, cs) in ts.rel.iter().skip(1) {
        for c in cs {
            let (&out, args) = c.as_slice().split_last()?;
            if out.polarity() {
                gates.push((v, args));
            }
        }
    }
    let mut vals = vec![0u64; ts.rel.num_var()];
    let mut samples = vec![];
    for run in 0..12 {
        let mut st: Vec<_> = ts
            .latch()
            .map(|v| match ts.init(v).and_then(|l| l.try_constant()) {
                Some(false) => 0,
                Some(true) => !0,
                None => rand(),
            })
            .collect();
        for step in 0..18 {
            for (v, &x) in ts.latch().zip(&st) {
                vals[usize::from(v)] = x;
            }
            for v in ts.input() {
                let mut input = rand();
                if run >= 4 {
                    input &= rand();
                }
                if run >= 8 {
                    input &= rand();
                }
                if step > 0 && enabled[usize::from(v)] {
                    input = 0;
                }
                vals[usize::from(v)] = input;
            }
            evaluate(&gates, &mut vals);
            samples.push(st);
            st = ts.latch().map(|v| read(&vals, ts.next(v.lit()))).collect();
        }
    }
    Some(samples)
}

// Infer a common word width from the spacing of runs of constant low bits.
// Interpret the remaining latches as possible pipeline enable signals.
fn propose(ts: &mut Transys, mode: &[usize], samples: &[Vec<u64>]) -> Option<Vec<Lit>> {
    let la: Vec<_> = ts.latch().map(|v| v.lit()).collect();
    let n = la.len();
    let zero: Vec<_> = (0..n).map(|j| samples.iter().all(|s| s[j] == 0)).collect();
    let mut runs = vec![];
    let mut j = 0;
    while j < n {
        if !zero[j] {
            j += 1;
            continue;
        }
        let st = j;
        while j < n && zero[j] {
            j += 1;
        }
        if j - st >= 3 {
            runs.push((st, j - st));
        }
    }
    let mut hist = vec![0; n + 1];
    for w in runs.windows(2) {
        hist[w[1].0 - w[0].0] += 1;
    }
    let width = (6..=64.min(n)).max_by_key(|&k| hist[k])?;
    let suffix = runs
        .iter()
        .filter(|&&(i, _)| i >= width / 2)
        .map(|&(_, l)| l)
        .min()?;
    let starts: Vec<_> = runs
        .iter()
        .filter_map(|&(i, _)| (i + suffix).checked_sub(width))
        .collect();
    if starts.len() < 4
        || starts.len() > 32
        || starts.windows(2).any(|w| w[1] - w[0] < width)
        || suffix >= width / 2
    {
        return None;
    }
    let ctrl: Vec<_> = (0..n)
        .filter(|&j| !mode.contains(&j) && !starts.iter().any(|&i| j >= i && j < i + width))
        .collect();
    if ctrl.len() > 24 {
        return None;
    }
    let ctrl: Vec<_> = ctrl
        .into_iter()
        .filter(|&c| samples.iter().any(|s| s[c] != 0))
        .collect();
    let mut inv = vec![!ts.bad[0]];
    // Unconditional alignment, followed by extra low zeros guarded by a mode.
    for &i in &starts {
        for j in width - suffix..width {
            inv.push(!la[i + j]);
        }
    }
    for k in 0..1usize << mode.len() {
        let pattern = |j: usize| k & (1 << j) != 0;
        let condition = ts.rel.new_and(
            mode.iter()
                .enumerate()
                .map(|(j, &i)| la[i].not_if(!pattern(j))),
        );
        let masks: Vec<_> = samples
            .iter()
            .map(|s| {
                mode.iter().enumerate().fold(!0u64, |m, (j, &i)| {
                    m & if pattern(j) { s[i] } else { !s[i] }
                })
            })
            .collect();
        for &i in &starts {
            for j in (1..width - suffix).rev() {
                if samples.iter().zip(&masks).any(|(s, &m)| m & s[i + j] != 0) {
                    break;
                }
                inv.push(ts.rel.new_or([!condition, !la[i + j]]));
            }
        }
    }
    for &c in &ctrl {
        let gate = la[c];
        for &i in &starts {
            if samples.iter().all(|s| s[c] & s[i] == 0) {
                inv.push(ts.rel.new_or([!gate, !la[i]]));
            }
        }
    }
    for &i in &starts {
        for &j in &starts {
            if i == j {
                continue;
            }
            // Parallel lexicographic comparison from the sign bit down. Only
            // build a comparator once, even when multiple enables imply the bound.
            let mut pred = None;
            for &c in &ctrl {
                if samples.iter().any(|s| s[c] & (s[i] | s[j]) != 0) {
                    continue;
                }
                let ok = samples.iter().all(|s| {
                    let mut active = s[c];
                    for k in 0..width - suffix {
                        if active & s[i + k] & !s[j + k] != 0 {
                            return false;
                        }
                        active &= !(s[i + k] ^ s[j + k]);
                        if active == 0 {
                            break;
                        }
                    }
                    true
                });
                if !ok {
                    continue;
                }
                let gt = *pred.get_or_insert_with(|| {
                    let end = width - suffix;
                    greater(ts, &la[i..i + end], &la[j..j + end])
                });
                inv.push(ts.rel.new_or([!la[c], !gt]));
                if inv.len() > 2048 {
                    return None;
                }
            }
        }
    }
    Some(inv)
}

fn greater(ts: &mut Transys, a: &[Lit], b: &[Lit]) -> Lit {
    let mut r = Lit::FALSE;
    for (&x, &y) in a.iter().zip(b).rev() {
        let higher = ts.rel.new_and([x, !y]);
        let no_lower = ts.rel.new_or([x, !y]);
        let prior = ts.rel.new_and([r, no_lower]);
        r = ts.rel.new_or([higher, prior]);
    }
    r
}

// Each cached core proves one next-state predicate from a subset of
// current-state predicates. If a hypothesis fails, discard it and follow
// dependencies from the property again. Any core that used the dropped
// hypothesis must be rechecked before we can include its conclusion.
fn inductive_subset(ts: &Transys, mut inv: Vec<Lit>, stop: impl Fn() -> bool) -> Option<Vec<Lit>> {
    if inv.first() != Some(&!ts.bad[0]) || inv.len() > 2048 || stop() {
        return None;
    }
    let mut si = cadical::CaDiCaL::new();
    ts.load_trans(&mut si, true);
    ts.load_init(&mut si);
    inv.retain(|&p| !stop() && si.solve_limited(&[!p], 500) == Some(false));
    if inv.first() != Some(&!ts.bad[0]) {
        return None;
    }
    let mut u = TransysUnroll::new(ts);
    u.unroll();
    let mut s = cadical::CaDiCaL::new();
    u.load_trans(&mut s, 0, true);
    u.load_trans(&mut s, 1, true);
    let mut live = vec![true; inv.len()];
    let mut cores: Vec<Option<Vec<usize>>> = vec![None; inv.len()];
    // A few whole-word equations can each require more conflicts than
    // a large family of bit predicates.
    let conflicts = if inv.len() <= 8 { 150_000 } else { 20_000 };
    let mut calls = 0;
    for _ in 0..128 {
        let mut used = vec![false; inv.len()];
        let mut pending = vec![0];
        let mut assumptions: Vec<_> = inv
            .iter()
            .enumerate()
            .filter_map(|(i, &l)| live[i].then_some(l))
            .collect();
        let mut changed = false;
        while let Some(i) = pending.pop() {
            if used[i] {
                continue;
            }
            used[i] = true;
            if cores[i]
                .as_ref()
                .is_none_or(|core| core.iter().any(|&k| !live[k]))
            {
                assumptions.push(!u.lit_next(inv[i], 1));
                calls += 1;
                if stop() || calls > 1024 {
                    return None;
                }
                let result = s.solve_limited(&assumptions, conflicts);
                if result != Some(false) {
                    if i == 0 {
                        return None;
                    }
                    // One step can falsify many proposed bounds. It remains
                    // feasible under every weaker set of assumptions. Never
                    // inspect a model when the solver ran out of conflicts.
                    if result == Some(true) {
                        for (j, &p) in inv.iter().enumerate() {
                            if live[j] && s.sat_value(u.lit_next(p, 1)) == Some(false) {
                                if j == 0 {
                                    return None;
                                }
                                live[j] = false;
                            }
                        }
                    }
                    live[i] = false;
                    changed = true;
                    break;
                }
                assumptions.pop();
                cores[i] = Some(
                    inv.iter()
                        .enumerate()
                        .filter_map(|(k, &l)| (live[k] && s.unsat_has(l)).then_some(k))
                        .collect(),
                );
            }
            pending.extend(cores[i].as_ref()?.iter().copied());
        }
        if !changed {
            return Some(
                inv.into_iter()
                    .zip(used)
                    .filter_map(|(l, keep)| keep.then_some(l))
                    .collect(),
            );
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unsigned_bounds_include_zero_and_all_ones() {
        let mut ts = Transys::new();
        let bits: Vec<_> = (0..8).map(|_| ts.new_var().lit()).collect();
        let gt = greater(&mut ts, &bits[..4], &bits[4..]);
        let mut solver = cadical::CaDiCaL::new();
        ts.load_trans(&mut solver, false);
        for n in 0..256 {
            let mut cube: Vec<_> = bits
                .iter()
                .enumerate()
                .map(|(k, &l)| l.not_if(n & (128 >> k) == 0))
                .collect();
            let larger = (n >> 4) > (n & 15);
            cube.push(gt.not_if(larger));
            assert!(!solver.solve(&cube));
            *cube.last_mut().unwrap() = gt.not_if(!larger);
            assert!(solver.solve(&cube));
        }
    }

    #[test]
    fn discard_failed_dependencies_even_after_proving_the_root() {
        // A three-stage delay. !z depends on !y, which depends on !x.
        for next in [Lit::TRUE, Lit::FALSE] {
            let mut ts = Transys::new();
            let x = ts.new_var();
            let y = ts.new_var();
            let z = ts.new_var();
            ts.add_latch(x, Some(Lit::FALSE), next);
            ts.add_latch(y, Some(Lit::FALSE), x.lit());
            ts.add_latch(z, Some(Lit::FALSE), y.lit());
            ts.bad.push(z.lit());
            let inv = vec![!z.lit(), !x.lit(), !y.lit(), x.lit()];
            assert!(inductive_subset(&ts, inv.clone(), || true).is_none());
            let closed = inductive_subset(&ts, inv, || false);
            if next == Lit::TRUE {
                assert!(closed.is_none());
            } else {
                assert_eq!(closed.unwrap(), vec![!z.lit(), !x.lit(), !y.lit()]);
            }
            ts.bad[0] = !z.lit();
            assert!(inductive_subset(&ts, vec![z.lit()], || false).is_none());
        }
    }

    #[test]
    fn alignment_proposals_must_survive_unsampled_inputs() {
        let mut ts = Transys::new();
        let input = ts.new_var();
        ts.add_input(input);
        let mode = ts.new_var();
        ts.add_latch(mode, None, mode.lit());
        for _ in 0..4 {
            for j in 0..8 {
                let bit = ts.new_var();
                let next = if j < 5 { input.lit() } else { Lit::FALSE };
                ts.add_latch(bit, Some(Lit::FALSE), next);
            }
        }
        ts.bad.push(ts.latch[6].lit());
        let samples = sample(&ts).unwrap();
        let inv = propose(&mut ts, &[0], &samples).unwrap();
        assert!(inductive_subset(&ts, inv, || false).is_some());
        // Retain the old samples, but allow the low bit to become one.
        let bit = ts.latch[6];
        ts.next.insert(bit, input.lit());
        let inv = propose(&mut ts, &[0], &samples).unwrap();
        assert!(inductive_subset(&ts, inv, || false).is_none());
    }
}
