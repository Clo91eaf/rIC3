//! Recover a counter as a sum of small differences. The learned equations
//! only guide an auxiliary IC3 search. Check its proposed invariant against
//! the original transition relation before returning a proof.
mod address;
mod track;

use super::{
    IC3, IC3Config,
    sim::{evaluate, read},
};
use crate::{
    BlProof, Engine, McResult,
    transys::{Transys, TransysIf, unroll::TransysUnroll},
};
use logicrs::{Lit, LitVec, Var, VarSymbols, satif::Satif};
use rand::{RngExt, SeedableRng, rngs::SmallRng};

// Two environment checks reading the same reset word suggest full and
// empty tests. In a ripple counter each higher bit reads more lower bits.
fn counter(ts: &Transys) -> Option<Vec<Var>> {
    let cone = ts.rel.fanins(ts.constraint().map(|x| x.var()));
    let mut seen = Vec::new();
    for v in ts.latch().filter(|v| cone.contains(v)) {
        let dep = ts.rel.fanins([ts.next(v.lit()).var()]);
        let mut word: Vec<_> = ts.latch().filter(|x| dep.contains(x)).collect();
        if !(12..=64).contains(&word.len())
            || word.iter().any(|&x| ts.init(x) != Some(Lit::FALSE))
            || ts.input().filter(|x| dep.contains(x)).count() > 2
        {
            continue;
        }
        if seen.contains(&word) {
            word.sort_by_cached_key(|&x| {
                let deps = ts.rel.fanins([ts.next(x.lit()).var()]);
                ts.latch().filter(|d| deps.contains(d)).count()
            });
            return Some(word);
        }
        seen.push(word);
    }
    None
}

type Slot = [Var; 4];

fn discover(ts: &Transys, word: &[Var], stop: &impl Fn() -> bool) -> Option<Vec<Slot>> {
    let mut gates = vec![];
    for (v, cs) in ts.rel.iter().skip(1) {
        for clause in cs {
            let (&out, args) = clause.as_slice().split_last()?;
            if out.polarity() {
                gates.push((v, args));
            }
        }
    }
    let mut rng = SmallRng::seed_from_u64(711);
    let mut values = vec![0u64; ts.rel.num_var()];
    let mut samples = vec![vec![]; ts.latch.len()];
    let mut zero = vec![];
    let mut one = vec![];
    for _ in 0..12 {
        let mut state: Vec<u64> = ts
            .latch()
            .map(|v| match ts.init(v).and_then(|l| l.try_constant()) {
                None => rng.random(),
                Some(true) => !0,
                Some(false) => 0,
            })
            .collect();
        for step in 0..56 {
            if stop() {
                return None;
            }
            let mut unassigned = u64::MAX;
            let prev = state.clone();
            for _ in 0..8 {
                for (v, &x) in ts.latch().zip(&prev) {
                    values[usize::from(v)] = x;
                }
                for v in ts.input() {
                    values[usize::from(v)] = rng.random();
                }
                evaluate(&gates, &mut values);
                let next: Vec<_> = ts
                    .latch()
                    .map(|v| read(&values, ts.next(v.lit())))
                    .collect();
                for (v, &x) in ts.latch().zip(&next) {
                    values[usize::from(v)] = x;
                }
                evaluate(&gates, &mut values);
                let legal = ts
                    .constraint()
                    .fold(unassigned, |a, l| a & read(&values, l));
                for (x, y) in state.iter_mut().zip(next) {
                    *x = (*x & !legal) | (y & legal);
                }
                unassigned &= !legal;
                if unassigned == 0 {
                    break;
                }
            }
            if step < 4 {
                continue;
            }
            for ((v, &x), row) in ts.latch().zip(&state).zip(&mut samples) {
                row.push(x);
                values[usize::from(v)] = x;
            }
            let hi = word[1..].iter().fold(0, |m, &v| m | values[usize::from(v)]);
            let low = values[usize::from(word[0])];
            zero.push(!(hi | low));
            one.push(!hi & low);
        }
    }
    // When the total is zero, every position must have matching issued
    // and completed counts. Look for bits agreeing on those samples only.
    let mut pairs = vec![];
    for (i, x) in samples.iter().enumerate() {
        if ts.init(ts.latch[i]) != Some(Lit::FALSE)
            || !x.iter().zip(&zero).any(|(&a, &m)| a & m != 0)
        {
            continue;
        }
        for (j, y) in samples.iter().enumerate() {
            if i == j || ts.init(ts.latch[j]) != Some(Lit::FALSE) {
                continue;
            }
            if (0..zero.len()).all(|k| (x[k] ^ y[k]) & zero[k] == 0) && x != y {
                pairs.push((i, j));
                if pairs.len() > 128 {
                    return None;
                }
            }
        }
    }
    // The low bits can differ in either direction (one outstanding or
    // two issued and one completed). The high bits can only differ in
    // one direction. Two outstanding at one position rule out total one.
    let mut slots = Vec::new();
    for &(a, b) in &pairs {
        let (x, y) = (&samples[a], &samples[b]);
        if !x.iter().zip(y).any(|(&u, &v)| u & !v != 0)
            || !x.iter().zip(y).any(|(&u, &v)| v & !u != 0)
        {
            continue;
        }
        for &(c, d) in &pairs {
            let (z, w) = (&samples[c], &samples[d]);
            if (0..one.len()).all(|k| {
                (z[k] & x[k]
                    | w[k] & y[k]
                    | w[k] & !z[k]
                    | y[k] & !x[k] & !z[k]
                    | z[k] & !w[k] & !y[k] & one[k])
                    == 0
            }) {
                slots.push([a, b, c, d].map(|j| ts.latch[j]));
            }
        }
    }

    (2..=8).contains(&slots.len()).then_some(slots)
}

fn total(ts: &mut Transys, slots: &[Slot], after: bool) -> (Vec<Lit>, Lit) {
    let mut invalid = Vec::new();
    let mut parts = Vec::new();
    for group in slots {
        let [a, b, c, d] = group.map(|v| if after { ts.next(v.lit()) } else { v.lit() });
        // The two one-hot pairs encode a+2c and b+2d. For legal values
        // 0 <= b+2d <= a+2c <= 2, their difference needs only two bits.
        let lo = ts.rel.new_xor(a, b);
        let hi = ts.rel.new_and([c, !b, !d]);
        parts.push(vec![lo, hi]);
        invalid.push(ts.rel.new_and([a, c]));
        invalid.push(ts.rel.new_and([b, d]));
        invalid.push(ts.rel.new_and([b, !a, !c]));
        invalid.push(ts.rel.new_and([d, !c]));
    }
    parts.resize(parts.len().next_power_of_two(), vec![Lit::FALSE; 2]);
    while parts.len() > 1 {
        parts = parts
            .chunks_exact(2)
            .map(|p| {
                let mut sum = Vec::new();
                let mut carry = Lit::FALSE;
                for (&x, &y) in p[0].iter().zip(&p[1]) {
                    let t = ts.rel.new_xor(x, y);
                    sum.push(ts.rel.new_xor(t, carry));
                    let c = ts.rel.new_and([x, y]);
                    let d = ts.rel.new_and([t, carry]);
                    carry = ts.rel.new_or([c, d]);
                }
                sum.push(carry);
                sum
            })
            .collect();
    }
    (parts.pop().unwrap(), ts.rel.new_or(invalid))
}

// Only the guessed equations and recovered state clauses enter this
// check. Neither the auxiliary transitions nor sampled states are assumed.
fn verify(
    mut proof: Transys,
    word: &[Var],
    slots: &[Slot],
    cubes: Vec<LitVec>,
    err: Var,
    predicates: &[(Var, Lit)],
    stop: &impl Fn() -> bool,
) -> Option<BlProof> {
    let (count, invalid) = total(&mut proof, slots, false);
    let mut errors = vec![invalid, proof.bad[0]];
    for (i, &v) in word.iter().enumerate() {
        errors.push(
            proof
                .rel
                .new_xor(v.lit(), count.get(i).copied().unwrap_or(Lit::FALSE)),
        );
    }
    // I(s) = exists flags. All true flags hold in s and no learned
    // cube is active. Enumerate just four possible valuations.
    let mut rejected = vec![];
    for mask in 0..1usize << predicates.len() {
        let mut failed = Vec::new();
        for (i, &(_, pred)) in predicates.iter().enumerate() {
            if mask >> i & 1 == 1 {
                failed.push(!pred);
            }
        }
        for cube in &cubes {
            let mut terms = Vec::new();
            for &l in cube.iter() {
                if l.var() == err {
                    terms.push(Lit::constant(!l.polarity()));
                } else if let Some(i) = predicates.iter().position(|&(v, _)| l.var() == v) {
                    terms.push(Lit::constant((mask >> i & 1 == 1) == l.polarity()));
                } else if l.var().is_constant() || proof.latch.contains(&l.var()) {
                    terms.push(l);
                } else {
                    return None;
                }
            }
            failed.push(proof.rel.new_and(terms));
        }
        rejected.push(proof.rel.new_or(failed));
    }
    errors.push(proof.rel.new_and(rejected));
    let bad = proof.rel.new_or(errors);
    check_invariant(proof, bad, &[], stop)
}

fn check_invariant(
    mut proof: Transys,
    bad: Lit,
    cases: &[LitVec],
    stop: &impl Fn() -> bool,
) -> Option<BlProof> {
    proof.bad[0] = bad;
    let mut base = cadical::CaDiCaL::new();
    proof.load_init(&mut base);
    proof.load_trans(&mut base, true);
    if stop() || base.solve_limited(&[bad], 20000)? {
        return None;
    }
    let mut u = TransysUnroll::new(&proof);
    u.unroll();
    let mut sat = cadical::CaDiCaL::new();
    u.load_trans(&mut sat, 0, true);
    u.load_trans(&mut sat, 1, true);
    let step = [!bad, u.lit_next(bad, 1)];
    if !cases.is_empty() {
        // Keep the same induction query throughout. A case is just a
        // restriction on a possible violation, never an extra hypothesis.
        for l in step {
            sat.add_clause(&[l]);
        }
        for case in cases {
            if stop() {
                return None;
            }
            let next = LitVec::from_iter(case.iter().map(|&l| u.lit_next(l, 1)));
            match sat.solve_limited(&next, 4096) {
                Some(true) => return None,
                Some(false) => sat.add_clause(&!next),
                None => break,
            }
        }
    }
    // Cases need not cover all violations. Check the entire step even
    // when every case was excluded or a local query ran out of budget.
    if stop() || sat.solve_limited(&step, 200000)? {
        return None;
    }
    Some(BlProof::new(proof))
}

fn rebuild(ts: &Transys, w: &mut Transys, map: &mut [Lit]) -> Option<()> {
    let remap = |map: &[Lit], l: Lit| map[usize::from(l.var())].not_if(!l.polarity());
    for (v, cs) in ts.rel.iter().skip(1) {
        if map[usize::from(v)] != v.lit()
            || ts
                .rel
                .dep(v)
                .iter()
                .all(|&x| map[usize::from(x)] == x.lit())
        {
            continue;
        }
        let mut on = vec![];
        for c in cs {
            let (&out, args) = c.as_slice().split_last()?;
            if out.var() != v {
                return None;
            }
            if out.polarity() {
                on.push(w.rel.new_and(args.iter().map(|&x| !remap(map, x))));
            }
        }
        map[usize::from(v)] = w.rel.new_or(on);
    }
    Some(())
}

// Rebuild the affected cones with the sum in place of the counter. An
// extra latch reports disagreements on transitions into legal states.
// It is false when lifting cubes. The final check includes every original
// counter bit, including high bits absent from the projected search.
fn project(
    ts: &Transys,
    word: &[Var],
    slots: &[Slot],
) -> Option<(Transys, Var, Option<track::Track>)> {
    let mut w = ts.clone();
    let (count, invalid) = total(&mut w, slots, false);
    let mut map: Vec<_> = (0..ts.rel.num_var()).map(|i| Var::new(i).lit()).collect();
    for (j, &v) in word.iter().enumerate() {
        map[usize::from(v)] = count.get(j).copied().unwrap_or(Lit::FALSE);
    }
    let tracker = track::bank(ts).and_then(|bank| bank.track(ts, &mut w));
    if let Some(t) = &tracker {
        t.substitute(&mut map);
    }
    rebuild(ts, &mut w, &mut map)?;
    let remap = |map: &[Lit], l: Lit| map[usize::from(l.var())].not_if(!l.polarity());
    for (&v, &l) in ts.next.iter() {
        w.next.insert(v, remap(&map, l));
    }
    let (after, _) = total(&mut w, slots, true);
    let diff: Vec<_> = word
        .iter()
        .zip(after)
        .map(|(&v, x)| {
            let y = w.next(v.lit());
            w.rel.new_xor(x, y)
        })
        .collect();
    let err = w.new_var();
    let delta = w.rel.new_or(diff);
    w.add_latch(err, Some(Lit::FALSE), delta);
    w.bad[0] = w.rel.new_or([err.lit(), invalid, remap(&map, ts.bad[0])]);
    Some((w, err, tracker))
}

impl IC3 {
    pub(super) fn occupancy_proof(&self) -> Option<BlProof> {
        let ts = &self.ots;
        if !self.cfg.adaptive
            || ts.bad.len() != 1
            || ts.constraint.is_empty()
            || !(64..=1024).contains(&ts.latch.len())
            || ts.rel.num_var() > 12000
            || self.is_interrupted()
        {
            return None;
        }
        if let Some(proof) = address::prove(self) {
            return Some(proof);
        }
        let word = counter(ts)?;

        let slots = discover(ts, &word, &|| self.is_interrupted())?;
        let (aux, err, tracker) = project(ts, &word, &slots)?;
        let mut cfg = IC3Config::default();
        cfg.adaptive = false;
        cfg.rseed = self.cfg.rseed;
        cfg.time_limit = Some(self.cfg.time_limit.map_or(12, |t| {
            t.saturating_sub(self.statistic.time.time().as_secs())
                .min(12)
        }));
        let mut inner = Self::new(cfg, aux, VarSymbols::default());
        inner.set_ctrl(self.ctrl.clone());
        if !matches!(inner.check()[0], McResult::UNSAT) {
            return None;
        }
        let mut cubes = inner.invariant();
        // Preprocessing may have merged registers relied on by the cubes.
        cubes.extend(inner.rst.eq_invariant());
        let mut proof = ts.clone();
        let predicates = match tracker {
            Some(t) => t.predicates(ts, &mut proof)?,
            None => vec![],
        };
        log::debug!(
            "checking {} clauses with {} occupancy terms and {} predicates",
            cubes.len(),
            slots.len(),
            predicates.len()
        );
        verify(proof, &word, &slots, cubes, err, &predicates, &|| {
            self.is_interrupted()
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use logicrs::satif::Satif;

    #[test]
    fn check_all_slot_encodings_and_carry() {
        let mut ts = Transys::new();
        let slots: [Slot; 2] = std::array::from_fn(|_| {
            std::array::from_fn(|_| {
                let v = ts.new_var();
                ts.add_input(v);
                v
            })
        });
        let (sum, invalid) = total(&mut ts, &slots, false);
        let mut sat = cadical::CaDiCaL::new();
        ts.load_trans(&mut sat, false);
        for mask in 0..256usize {
            let mut expected = 0;
            let mut good = true;
            for j in 0..2 {
                let b = mask >> (4 * j);
                let issued = (b & 1) + (b >> 1 & 2);
                let done = (b >> 1 & 1) + (b >> 2 & 2);
                good &= issued <= 2 && done <= issued;
                expected += issued.saturating_sub(done);
            }
            let mut input: Vec<_> = ts
                .input()
                .enumerate()
                .map(|(i, v)| v.lit().not_if(mask >> i & 1 == 0))
                .collect();
            assert!(sat.solve(&input));
            input.push(invalid.not_if(!good));
            assert!(!sat.solve(&input));
            input.pop();
            if good {
                for (i, &x) in sum.iter().enumerate() {
                    input.push(x.not_if(expected >> i & 1 != 0));
                    assert!(!sat.solve(&input));
                    input.pop();
                }
            }
        }
    }

    #[test]
    fn reject_wrong_initial_or_missing_high_bit_even_if_low_bits_match() {
        let mut ts = Transys::new();
        let mut reg = || {
            let v = ts.new_var();
            ts.add_latch(v, Some(Lit::FALSE), v.lit());
            v
        };
        let word: [Var; 12] = std::array::from_fn(|_| reg());
        let slots: [Slot; 2] = std::array::from_fn(|_| std::array::from_fn(|_| reg()));
        ts.bad.push(Lit::FALSE);
        let (_, err, _) = project(&ts, &word, &slots).unwrap();
        let check = |t| {
            verify(
                t,
                &word,
                &slots,
                vec![LitVec::from(err.lit())],
                err,
                &[],
                &|| false,
            )
        };
        assert!(check(ts.clone()).is_some());
        ts.next.insert(word[11], Lit::TRUE);
        assert!(check(ts.clone()).is_none());
        ts.next.insert(word[11], Lit::FALSE);
        ts.init.insert(word[11], Lit::TRUE);
        assert!(check(ts).is_none());
    }
}

#[cfg(test)]
mod projection_tests {
    use super::*;

    #[test]
    fn track_register_copy_without_rewriting_auxiliary_latches() {
        let mut ts = Transys::new();
        let h: [Lit; 3] = std::array::from_fn(|_| {
            let i = ts.new_var();
            ts.add_input(i);
            i.lit()
        });
        let mut eq = vec![];
        for _ in 0..12 {
            let input = ts.new_var();
            ts.add_input(input);
            let [a, b, c] = std::array::from_fn(|_| ts.new_var());
            for (v, hold, data) in [
                (a, h[0], input.lit()),
                (b, h[1], c.lit()),
                (c, h[2], input.lit()),
            ] {
                let l = ts.rel.new_ite(hold, v.lit(), data);
                ts.add_latch(v, Some(Lit::FALSE), l);
            }
            eq.push(!ts.rel.new_xor(a.lit(), b.lit()));
        }
        let relation = ts.rel.new_and(eq);
        let flag = ts.new_var();
        ts.add_latch(flag, Some(Lit::FALSE), relation);
        ts.bad.push(flag.lit());
        let slot = std::array::from_fn(|_| {
            let x = ts.new_var();
            ts.add_latch(x, Some(Lit::FALSE), x.lit());
            x
        });
        let (w, _, tracker) = project(&ts, &[], &[slot]).unwrap();
        let predicates = tracker.unwrap().predicates(&ts, &mut ts.clone()).unwrap();
        assert_eq!(predicates.len(), 2);
        assert_eq!(predicates[0].1, relation);
        assert_eq!(w.next(flag.lit()), predicates[0].0.lit());
        for (v, _) in predicates {
            assert_eq!(w.init(v), Some(Lit::FALSE));
        }
    }

    #[test]
    fn existence_of_flag_assignment_is_checked_on_original_successors() {
        let mut ts = Transys::new();
        let mut reg = || {
            let v = ts.new_var();
            ts.add_latch(v, Some(Lit::FALSE), v.lit());
            v
        };
        let slot = std::array::from_fn(|_| reg());
        let x = reg();
        ts.bad.push(Lit::FALSE);
        let mut aux = ts.clone();
        let err = aux.new_var();
        let p = aux.new_var();
        let q = aux.new_var();
        // Require P and forbid Q. Both predicates hold at reset, but a
        // false flag makes no assertion about its corresponding predicate.
        let check = |ts| {
            verify(
                ts,
                &[],
                &[slot],
                vec![LitVec::from(!p.lit()), LitVec::from(q.lit())],
                err,
                &[(p, !x.lit()), (q, !x.lit())],
                &|| false,
            )
        };
        assert!(check(ts.clone()).is_some());
        ts.next.insert(x, Lit::TRUE);
        assert!(check(ts).is_none());
    }
}
