//! Approximate states that can reach an error by expanding one target at a
//! time. Every possible predecessor is included in the next set. A spurious
//! predecessor can make the base case fail, never prove a false invariant.
use super::super::Prop;
use super::{Case, Query, Refutations, Window, enumerate, value};
use crate::{
    BlProof,
    transys::{Transys, TransysIf},
};
use logicrs::Lit;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

pub(in crate::ic3::guided) struct Samples {
    predicates: Vec<Lit>,
    prefix: usize,
    rows: BTreeMap<Vec<bool>, (usize, Vec<Lit>)>,
}

impl Samples {
    pub(in crate::ic3::guided) fn functional(ts: &Transys) -> bool {
        ts.constraint.len() == 1
            && ts.init.len() == ts.latch.len()
            && (128..=1024).contains(&ts.latch.len())
            && (3..=8).contains(&(ts.latch.len() % 32))
            && (ts.latch.len()..=4096).contains(&ts.input.len())
            && ts.input.len().is_multiple_of(32)
            && (250_000..=1_500_000).contains(&ts.rel.num_var())
    }

    pub(in crate::ic3::guided) fn new(ts: &Transys) -> Option<Self> {
        Self::with_prefix(ts, ts.latch.len() % 32)
    }

    fn with_prefix(ts: &Transys, prefix: usize) -> Option<Self> {
        if ts.bad.len() != 1
            || (!Self::functional(ts) && (ts.init.len() != 2 || !ts.constraint.is_empty()))
            || !(3..=8).contains(&prefix)
            || ts.latch.len() < 128
            || ts.input.len() < ts.latch.len()
            || ts.rel.num_var() > 1_500_000
        {
            return None;
        }
        // Select predicates supported by a single state word which feed
        // many mixed expressions. No input may occur in their support.
        let mut group = vec![0usize; ts.rel.num_var()];
        let mut size = vec![0usize; group.len()];
        let mut refs = vec![0usize; group.len()];
        for (j, &v) in super::word_latches(ts, prefix).iter().enumerate() {
            group[usize::from(v)] = 1 + j / 32;
        }
        for (v, _) in ts.rel.iter().skip(1) {
            let i = usize::from(v);
            let deps = ts.rel.dep(v);
            let Some(&first) = deps.first() else { continue };
            let word = group[usize::from(first)];
            if word != 0 && deps.iter().all(|&d| group[usize::from(d)] == word) {
                group[i] = word;
            }
            for &d in deps {
                let j = usize::from(d);
                size[i] = (size[i] + size[j] + 1).min(256);
                if group[i] == 0 && group[j] != 0 {
                    refs[j] += 1;
                }
            }
        }
        let mut predicates: Vec<_> = ts
            .rel
            .var_iter_woc()
            .filter(|&v| {
                let i = usize::from(v);
                refs[i] >= 10 && (5..256).contains(&size[i])
            })
            .map(|v| v.lit())
            .collect();
        if !(4..=32).contains(&predicates.len()) {
            return None;
        }
        if ts.constraint.is_empty() {
            predicates.extend(ts.latch().take(prefix).map(|v| v.lit()));
        } else {
            let control = &ts.latch[ts.latch.len() - prefix..];
            // Look for a control bit updated from the first input word.
            // We omit the constraint in the proof, so even an illegal
            // transition must preserve the returned invariant.
            if !control.iter().any(|&v| {
                let cone = ts.rel.fanins([ts.next(v.lit()).var()]);
                ts.input()
                    .filter(|i| cone.contains(i))
                    .eq(ts.input().take(32))
            }) {
                return None;
            }
            predicates.extend(control.iter().rev().map(|v| v.lit()));
        }
        Some(Self {
            predicates,
            prefix,
            rows: BTreeMap::new(),
        })
    }

    // Use up to two representatives per guard valuation. More observations
    // can still remove bits from the intersection for this row.
    pub(in crate::ic3::guided) fn observe(&mut self, p: &mut Prop<'_>, state: &[Lit]) -> bool {
        let key = self.predicates.iter().map(|&l| p.eval(l, 0) > 0).collect();
        let (count, common) = self
            .rows
            .entry(key)
            .or_insert_with(|| (0, state[self.prefix..].to_vec()));
        common.retain(|&l| p.get(l) > 0);
        *count += 1;
        *count <= 2
    }

    pub(in crate::ic3::guided) fn close(
        &self,
        ts: &Transys,
        stop: impl Fn() -> bool,
    ) -> Option<BlProof> {
        if stop() {
            return None;
        }
        self.expand(ts.clone(), &[], 0, stop).map(BlProof::new)
    }

    // Only the given region has been checked for inductiveness. Return
    // a candidate circuit, never a proof, until the complement is covered.
    pub(in crate::ic3::guided) fn conditional(
        ts: Transys,
        region: &[Lit],
        input: usize,
        stop: impl Fn() -> bool,
    ) -> Option<Transys> {
        let rows = Self::with_prefix(&ts, region.len())?;
        rows.expand(ts, region, input, stop)
    }

    fn expand(
        &self,
        mut proof: Transys,
        region: &[Lit],
        input: usize,
        stop: impl Fn() -> bool,
    ) -> Option<Transys> {
        let mut queue = VecDeque::from([proof.bad[0]]);
        let guards = &self.predicates;
        let mut cache = Refutations::default();
        for step in 0..32 {
            if stop() {
                return None;
            }
            let Some(target) = queue.pop_front() else {
                Window::new(&proof).base(1, &stop)?;
                return Some(proof);
            };
            let window = Window::new(&proof);
            let query = Query::Predecessors {
                target,
                predicates: guards,
                region,
                input,
            };
            let mut found = BTreeSet::new();
            let cases = enumerate(&window, query, &stop, &mut cache, |vals, groups, cache| {
                let row: Vec<_> = guards.iter().map(|&l| value(vals, l) > 0).collect();
                let sample = self.rows.get(&row).map(|(_, bits)| bits.as_slice());
                match window.check_case(vals, groups, sample, Some(cache), &stop)? {
                    Case::Excluded => Some(usize::MAX),
                    Case::Possible(core) => {
                        // A whole row covers every input. If the restriction
                        // uses a core, cover just the tested input assignment.
                        let n = if core.is_empty() {
                            guards.len()
                        } else {
                            usize::MAX
                        };
                        found.insert((row, core));
                        (found.len() <= 32).then_some(n)
                    }
                }
            })?;
            log::debug!(
                "Backward target {step}: {cases} cases, {} predecessors",
                found.len()
            );
            if found.is_empty() {
                continue;
            }
            let mut errors = vec![proof.bad[0]];
            for (row, core) in found {
                let mut pred = proof
                    .rel
                    .new_and(guards.iter().zip(row).map(|(&l, b)| l.not_if(!b)));
                if !core.is_empty() {
                    let hold = proof.rel.new_and(core);
                    pred = proof.rel.new_and([pred, !hold]);
                }
                queue.push_back(pred);
                errors.push(pred);
            }
            proof.bad[0] = proof.rel.new_or(errors);
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn conditional_closure_checks_exits_and_unrestricted_initial_states() {
        let mut ts = Transys::new();
        let input = ts.new_var();
        ts.add_input(input);
        let control = ts.new_var();
        let err = ts.new_var();
        ts.add_latch(control, Some(Lit::TRUE), Lit::FALSE);
        let leave = ts.rel.new_and([control.lit(), input.lit()]);
        ts.add_latch(err, Some(Lit::FALSE), leave);
        ts.bad.push(err.lit());
        let rows = Samples {
            predicates: vec![control.lit()],
            prefix: 1,
            rows: BTreeMap::new(),
        };
        // The only violating transition leaves the selected region.
        assert!(
            rows.expand(ts.clone(), &[control.lit()], 0, || false)
                .is_none()
        );
        assert!(
            rows.expand(ts.clone(), &[!control.lit()], 0, || false)
                .is_some()
        );
        ts.init.insert(err, Lit::TRUE);
        assert!(rows.expand(ts, &[!control.lit()], 0, || false).is_none());
    }

    #[test]
    fn control_suffix_does_not_assume_environment_constraints() {
        let mut ts = Transys::new();
        let input = ts.new_var();
        ts.add_input(input);
        for _ in 0..32 {
            let v = ts.new_var();
            ts.add_latch(v, Some(Lit::FALSE), v.lit());
        }
        let control = ts.new_var();
        ts.add_latch(control, Some(Lit::FALSE), input.lit());
        ts.bad.push(control.lit());
        ts.constraint.push(!input.lit());
        assert_eq!(super::super::word_latches(&ts, 1), &ts.latch[..32]);
        let rows = Samples {
            predicates: vec![control.lit()],
            prefix: 0,
            rows: BTreeMap::new(),
        };
        // The constraint is sufficient for safety. The stronger search
        // deliberately includes the otherwise illegal transition to bad.
        assert!(rows.close(&ts, || false).is_none());
        ts.next.insert(control, Lit::FALSE);
        assert!(rows.close(&ts, || false).is_some());
    }

    #[test]
    fn a_sampled_bit_is_an_obligation_including_at_the_initial_state() {
        let mut ts = Transys::new();
        let i = ts.new_var();
        ts.add_input(i);
        let phase = ts.new_var();
        let data = ts.new_var();
        let err = ts.new_var();
        ts.add_latch(phase, Some(Lit::FALSE), !phase.lit());
        ts.add_latch(data, Some(Lit::FALSE), Lit::FALSE);
        ts.add_latch(err, Some(Lit::FALSE), data.lit());
        ts.bad.push(err.lit());
        let rows = Samples {
            predicates: vec![phase.lit()],
            prefix: 1,
            rows: [false, true]
                .into_iter()
                .map(|p| (vec![p], (1, vec![!data.lit()])))
                .collect(),
        };
        // The guard alone cannot exclude any phase. The consensus bit
        // explains why the error is unreachable at both phases.
        assert!(rows.close(&ts, || false).is_some());
        assert!(rows.close(&ts, || true).is_none());
        ts.init.insert(data, Lit::TRUE);
        assert!(rows.close(&ts, || false).is_none());
        ts.init.insert(data, Lit::FALSE);
        ts.next.insert(data, i.lit());
        assert!(rows.close(&ts, || false).is_none());
    }

    #[test]
    fn predecessor_rows_must_cover_all_input_choices() {
        let mut ts = Transys::new();
        let i = ts.new_var();
        ts.add_input(i);
        let phase = ts.new_var();
        let err = ts.new_var();
        ts.add_latch(phase, Some(Lit::FALSE), phase.lit());
        let step = ts.rel.new_and([phase.lit(), i.lit()]);
        ts.add_latch(err, Some(Lit::FALSE), step);
        ts.bad.push(err.lit());
        let rows = Samples {
            predicates: vec![phase.lit()],
            prefix: 1,
            rows: BTreeMap::new(),
        };
        assert!(rows.close(&ts, || false).is_some());
        ts.next.insert(phase, !i.lit());
        assert!(rows.close(&ts, || false).is_none());
    }

    #[test]
    fn all_transitions_respect_the_returned_invariant_even_with_misleading_samples() {
        // Truth tables indexed by (input, data, phase). Try both values
        // of a guessed data bit, even when it disagrees with the reset.
        let mut seed = 731u32;
        let mut next_table = || {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            (seed >> 24) as u8
        };
        let mut proved = 0;
        for trial in 0..256 {
            let mut ts = Transys::new();
            let phase = ts.new_var();
            let data = ts.new_var();
            let input = ts.new_var();
            ts.add_input(input);
            let vars = [phase, data, input];
            let rows: Vec<_> = (0..8)
                .map(|k| {
                    ts.rel.new_and(
                        vars.iter()
                            .enumerate()
                            .map(|(j, v)| v.lit().not_if(k & (1 << j) == 0)),
                    )
                })
                .collect();
            let tables = [next_table(), next_table(), next_table() & 0xee];
            let [p, d, bad] = tables.map(|table| {
                ts.rel.new_or(
                    rows.iter()
                        .enumerate()
                        .filter_map(|(k, &r)| (table & (1 << k) != 0).then_some(r)),
                )
            });
            ts.add_latch(phase, Some(Lit::FALSE), p);
            ts.add_latch(data, Some(Lit::FALSE), d);
            ts.bad.push(bad);
            let hints = Samples {
                predicates: vec![!phase.lit()],
                prefix: 1,
                rows: BTreeMap::from([(vec![true], (1, vec![data.lit().not_if(trial % 2 == 0)]))]),
            };
            let Some(proof) = hints.close(&ts, || false) else {
                continue;
            };
            proved += 1;
            let mut eval = Prop::new(&proof);
            let excluded: Vec<_> = (0..8)
                .map(|k| {
                    eval.reset();
                    for (j, v) in vars.iter().enumerate() {
                        eval.set(v.lit().not_if(k & (1 << j) == 0));
                    }
                    let b = eval.eval(proof.bad[0], 0);
                    assert_ne!(b, 0);
                    b > 0
                })
                .collect();
            assert!(!excluded[0] && !excluded[4]);
            for k in 0..8 {
                if excluded[k] {
                    continue;
                }
                assert_eq!(tables[2] & (1 << k), 0);
                let s = usize::from((tables[0] >> k & 1) | ((tables[1] >> k & 1) << 1));
                assert!(!excluded[s] && !excluded[s + 4], "trial {trial} row {k}");
            }
        }
        assert!(proved > 0);
    }
}
