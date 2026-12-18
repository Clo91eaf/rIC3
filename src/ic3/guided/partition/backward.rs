//! Approximate states that can reach an error by expanding one target at a
//! time. Every possible predecessor is included in the next set. A spurious
//! predecessor can make the base case fail, never prove a false invariant.
use super::super::Prop;
use super::{Case, CaseMap, Cone, Query, Refutations, Window, enumerate, shared::Shared, value};
use crate::transys::{Transys, TransysIf};
use logicrs::Lit;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[derive(Clone, Copy, PartialEq)]
enum Strategy {
    Separate,
    Folded,
    Probe,
    Shared,
    Ranges,
}

enum Outcome {
    Closed,
    SplitWord,
}

struct Target {
    gate: Lit,
    row: Vec<bool>,
    restricted: bool,
}

impl Target {
    // Keep differences within one arithmetic word. Otherwise a single
    // query may have to reconstruct several independent data paths.
    fn merge_rows(
        &self,
        proof: &mut Transys,
        queue: &mut VecDeque<Self>,
        guards: &[Lit],
        controls: usize,
        cones: &[Cone],
    ) -> Lit {
        if self.restricted || self.row.is_empty() {
            return self.gate;
        }
        let split = guards.len() - controls;
        let mut varying = vec![false; guards.len()];
        let mut gates = vec![self.gate];
        // Limit both the size of the disjunction and the number of
        // predicates lost to propagation. Neither affects soundness.
        queue.retain(|other| {
            if gates.len() >= 9 || other.restricted || self.row[split..] != other.row[split..] {
                return true;
            }
            let diff = |i: usize| varying[i] || self.row[i] != other.row[i];
            let mut word = None;
            let mut count = 0;
            for i in (0..split).filter(|&i| diff(i)) {
                let w = cones[super::idx(guards[i])].word;
                count += 1;
                if w == 0 || *word.get_or_insert(w) != w || count > 6 {
                    return true;
                }
            }
            if count < 2 {
                return true;
            }
            for (i, bit) in varying.iter_mut().enumerate() {
                *bit |= self.row[i] != other.row[i];
            }
            gates.push(other.gate);
            false
        });
        if gates.len() == 1 {
            return self.gate;
        }
        // Common literals aid propagation. Only the disjunction specifies
        // exactly which combinations of the remaining bits were queued.
        let union = proof.rel.new_or(gates);
        let common = guards
            .iter()
            .zip(&self.row)
            .enumerate()
            .filter(|&(i, _)| !varying[i])
            .map(|(_, (&l, &b))| l.not_if(!b));
        proof.rel.new_and(common.chain([union]))
    }
}

// For a single cube C the queued target is row AND NOT(AND C).
// Its states violate at least one literal of C. The union of earlier
// targets for this row therefore covers every violation of any literal
// recorded here, even if the literals came from different targets.
#[derive(Default)]
struct RowBounds(BTreeMap<Vec<bool>, BTreeSet<Lit>>);

impl RowBounds {
    fn covered(&mut self, row: &[bool], cover: &[Vec<Lit>]) -> bool {
        // An empty cover adds the entire row. A disjunction of cubes
        // cannot be treated as a single conjunction.
        let [cube] = cover else { return false };
        let known = self.0.entry(row.to_vec()).or_default();
        let before = known.len();
        known.extend(cube.iter().copied());
        before == known.len()
    }
}

pub(in crate::ic3::guided) struct Samples {
    predicates: Vec<Lit>,
    prefix: usize,
    rows: BTreeMap<Vec<bool>, Vec<Vec<Lit>>>,
}

// Try the common bits first. If they do not suffice, split on the first
// disagreement and prove both groups separately. Only SAT-refuted cubes
// enter the cover. A failed leaf or exhausted budget discards the result.
pub(super) fn cover_samples(
    samples: &[Vec<Lit>],
    mut refute: impl FnMut(&[Lit], bool) -> Option<Vec<Lit>>,
) -> Option<Vec<Vec<Lit>>> {
    let mut stack = vec![samples.iter().collect::<Vec<_>>()];
    let mut cover = vec![];
    while let Some(group) = stack.pop() {
        let mut common = vec![];
        let mut split = None;
        for (i, &l) in group.first()?.iter().enumerate() {
            if group.iter().all(|v| v[i] == l) {
                common.push(l);
            } else if split.is_none() {
                split = Some(i);
            }
        }
        let core = refute(&common, split.is_some())?;
        if !core.is_empty() {
            cover.push(core);
            continue;
        }
        // Each pending group needs at least one cube.
        if stack.len() + cover.len() + 2 > 32 {
            return None;
        }
        let i = split?;
        let (yes, no) = group.into_iter().partition(|v| v[i].polarity());
        stack.push(yes);
        stack.push(no);
    }
    Some(cover)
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

    // Expand only two representatives, but keep the joint valuations for
    // later queries. Intersecting bits up front loses correlations.
    pub(in crate::ic3::guided) fn observe(&mut self, p: &mut Prop<'_>, state: &[Lit]) -> bool {
        let key = self.predicates.iter().map(|&l| p.eval(l, 0) > 0).collect();
        let row = self.rows.entry(key).or_default();
        row.push(state[self.prefix..].to_vec());
        row.len() <= 2
    }

    // Expansion appends gates and changes just the bad literal. A successful
    // search leaves the proof in place. Restore both on every unsuccessful
    // return, including cancellation, so the next engine sees the input DAG.
    pub(in crate::ic3::guided) fn close(
        &self,
        ts: &mut Transys,
        fold: bool,
        stop: impl Fn() -> bool,
    ) -> Option<()> {
        let last = ts.rel.max_var();
        let bad = ts.bad[0];
        // Building the full two-frame relation and retaining the guard
        // snapshots pays off only when rebuilding each target is expensive.
        let ranges = fold && ts.constraint.is_empty() && !self.rows.is_empty();
        let mut strategy = if self.rows.is_empty() {
            Strategy::Separate
        } else if ts.rel.num_var() >= 1_000_000 {
            Strategy::Shared
        } else if ranges {
            Strategy::Probe
        } else if fold {
            Strategy::Folded
        } else {
            Strategy::Separate
        };
        // On a split within a single bounded word, try intervals before
        // pursuing the bit cover. If they fail, the original search can
        // still run to completion without triggering another switch.
        let mut resume = false;
        loop {
            if strategy == Strategy::Ranges {
                log::debug!("Retrying backward closure with bounded word projection");
            }
            let outcome = self.expand(ts, &[], 0, strategy, &stop);
            if matches!(outcome, Some(Outcome::Closed)) {
                return Some(());
            }
            ts.rel.truncate_after(last);
            ts.bad[0] = bad;
            if stop() {
                return None;
            }
            strategy = match strategy {
                Strategy::Probe | Strategy::Shared if ranges => {
                    resume = matches!(outcome, Some(Outcome::SplitWord));
                    Strategy::Ranges
                }
                Strategy::Ranges if resume => Strategy::Folded,
                _ => return None,
            };
        }
    }

    // Only the given region has been checked for inductiveness. Return
    // a candidate circuit, never a proof, until the complement is covered.
    pub(in crate::ic3::guided) fn conditional(
        mut ts: Transys,
        region: &[Lit],
        input: usize,
        stop: impl Fn() -> bool,
    ) -> Option<Transys> {
        let rows = Self::with_prefix(&ts, region.len())?;
        let Outcome::Closed = rows.expand(&mut ts, region, input, Strategy::Separate, stop)? else {
            return None;
        };
        Some(ts)
    }

    fn expand(
        &self,
        proof: &mut Transys,
        region: &[Lit],
        input: usize,
        strategy: Strategy,
        stop: impl Fn() -> bool,
    ) -> Option<Outcome> {
        let mut queue = VecDeque::from([Target {
            gate: proof.bad[0],
            row: Vec::new(),
            restricted: false,
        }]);
        let mut bounds = RowBounds::default();
        let guards = &self.predicates;
        let mut cache = Refutations {
            shared: matches!(strategy, Strategy::Shared | Strategy::Ranges),
            ranges: (strategy == Strategy::Ranges).then(super::ranges::Ranges::default),
            cofactors: (strategy != Strategy::Separate)
                .then(|| super::cofactor::Cofactors::new(proof.rel.num_var())),
            ..Default::default()
        };
        let mut cones = vec![];
        let mut shared = None;
        let (limit, max_rows) = match strategy {
            Strategy::Ranges => (400, 180),
            _ if self.rows.is_empty() => (32, 32),
            _ => (160, 32),
        };
        for step in 0..limit {
            if stop() {
                return None;
            }
            let Some(goal) = queue.pop_front() else {
                Window::new(proof).base(1, &stop)?;
                return Some(Outcome::Closed);
            };
            // During the first whole-row queries let SAT learn cores that
            // also prune unobserved rows. Once interval obligations reach
            // the front of the queue, screen the remaining sampled cases.
            cache.bounds_started |= strategy == Strategy::Ranges && goal.restricted;
            let target = if strategy == Strategy::Shared {
                goal.merge_rows(proof, &mut queue, guards, self.prefix, &cones)
            } else {
                goal.gate
            };
            let window = Window::new(proof);
            let query = Query::Predecessors {
                target,
                predicates: guards,
                region,
                input,
            };
            let mut found = BTreeSet::new();
            let mut cover =
                |vals: &[i8], groups: &[Cone], map: &mut CaseMap, cache: &mut Refutations| {
                    let row: Vec<_> = guards.iter().map(|&l| value(vals, l) > 0).collect();
                    let sample = self.rows.get(&row).map(Vec::as_slice);
                    match window.check_case(vals, groups, map, sample, Some(cache), &stop)? {
                        Case::Excluded => Some(usize::MAX),
                        Case::Possible(cover) => {
                            // A whole row covers every input. If the restriction
                            // uses a core, cover just the tested input assignment.
                            let n = if cover.is_empty() {
                                guards.len()
                            } else {
                                usize::MAX
                            };
                            found.insert((row, cover));
                            (found.len() <= max_rows).then_some(n)
                        }
                    }
                };
            let cases = if cache.shared {
                if shared.is_none() {
                    shared = Some(Shared::new(&window, query, &mut cones)?);
                }
                shared
                    .as_mut()?
                    .enumerate(&window, target, &mut cones, &stop, &mut cache, &mut cover)?
            } else {
                enumerate(&window, query, &mut cones, &stop, &mut cache, cover)?
            };
            log::debug!(
                "Backward target {step}: {cases} cases, {} predecessors",
                found.len()
            );
            if found.is_empty() {
                continue;
            }
            if strategy == Strategy::Probe
                && found.iter().any(|(_, cover)| {
                    super::ranges::Ranges::covers_one_word(proof, self.prefix, &self.rows, cover)
                })
            {
                log::debug!("Bit cover split within one bounded word at target {step}");
                return Some(Outcome::SplitWord);
            }
            if step == 0 && strategy == Strategy::Ranges {
                // Append interval gates only after the shared projection has
                // frozen the state interface in both frames.
                cache.ranges = Some(super::ranges::Ranges::propose(
                    proof,
                    self.prefix,
                    &self.rows,
                )?);
            }
            let mut errors = vec![proof.bad[0]];
            for (row, cover) in found {
                if strategy == Strategy::Ranges && bounds.covered(&row, &cover) {
                    continue;
                }
                let mut pred = proof
                    .rel
                    .new_and(guards.iter().zip(&row).map(|(&l, &b)| l.not_if(!b)));
                let restricted = !cover.is_empty();
                if restricted {
                    // Each cube refutes the current branch. Add the rest
                    // of the row to the backward set, including all states
                    // outside the samples that no cube covers.
                    let cubes = cover
                        .into_iter()
                        .map(|bits| proof.rel.new_and(bits))
                        .collect::<Vec<_>>();
                    let hold = proof.rel.new_or(cubes);
                    pred = proof.rel.new_and([pred, !hold]);
                }
                queue.push_back(Target {
                    gate: pred,
                    row,
                    restricted,
                });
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
    fn paired_rows_retain_the_disjunction_and_skip_restricted_targets() {
        let mut ts = Transys::new();
        let guards = std::array::from_fn::<_, 4, _>(|_| ts.new_var().lit());
        let mut goal = |mask: u8, restricted| {
            let row: Vec<_> = (0..4).map(|i| mask & (1 << i) != 0).collect();
            let gate = ts
                .rel
                .new_and(guards.iter().zip(&row).map(|(&l, &b)| l.not_if(!b)));
            Target {
                gate,
                row,
                restricted,
            }
        };
        let first = goal(0b0101, false);
        let mut queue = VecDeque::from([
            goal(0b0001, false), // one differing predicate
            goal(0b1100, false), // different control location
            goal(0b0011, true),
            goal(0b0110, false),
        ]);
        let cones = [Cone {
            word: 1,
            ..Default::default()
        }; 5];
        let pair = first.merge_rows(&mut ts, &mut queue, &guards, 1, &cones);
        assert_eq!(queue.len(), 3);
        assert_eq!(
            first.merge_rows(&mut ts, &mut queue, &guards, 1, &cones),
            first.gate
        );
        for mask in 0..16 {
            let mut prop = Prop::new(&ts);
            for (i, &l) in guards.iter().enumerate() {
                prop.set(l.not_if(mask & (1 << i) == 0));
            }
            assert_eq!(
                prop.eval(pair, 0),
                if matches!(mask, 5 | 6) { 1 } else { -1 }
            );
        }
    }

    #[test]
    fn merged_rows_share_one_word_and_keep_the_exact_union() {
        let mut ts = Transys::new();
        let guards = std::array::from_fn::<_, 5, _>(|_| ts.new_var().lit());
        let mut cones = vec![Cone::default(); ts.rel.num_var()];
        for (&g, word) in guards.iter().zip([1, 1, 1, 2, 0]) {
            cones[super::super::idx(g)].word = word;
        }
        let mut goal = |mask: u8| {
            let row: Vec<_> = (0..5).map(|i| mask & (1 << i) != 0).collect();
            let gate = ts
                .rel
                .new_and(guards.iter().zip(&row).map(|(&l, &b)| l.not_if(!b)));
            Target {
                gate,
                row,
                restricted: false,
            }
        };
        let first = goal(0);
        let cross_word = goal(9);
        let pending = cross_word.gate;
        let mut queue = VecDeque::from([goal(3), cross_word, goal(5)]);
        let merged = first.merge_rows(&mut ts, &mut queue, &guards, 1, &cones);
        assert_eq!(queue.len(), 1);
        assert_eq!(queue[0].gate, pending);
        for mask in 0..32 {
            let mut prop = Prop::new(&ts);
            for (i, &l) in guards.iter().enumerate() {
                prop.set(l.not_if(mask & (1 << i) == 0));
            }
            assert_eq!(
                prop.eval(merged, 0),
                if matches!(mask, 0 | 3 | 5) { 1 } else { -1 }
            );
        }
    }

    #[test]
    fn queued_bounds_cover_only_single_cube_violations_in_the_same_row() {
        let mut ts = Transys::new();
        let a = ts.new_var().lit();
        let b = ts.new_var().lit();
        let mut bounds = RowBounds::default();
        let row = [false, true];
        assert!(!bounds.covered(&row, &[]));
        assert!(!bounds.covered(&row, &[vec![a], vec![b]]));
        assert!(!bounds.covered(&row, &[vec![a]]));
        assert!(!bounds.covered(&row, &[vec![b]]));
        assert!(bounds.covered(&row, &[vec![b, a]]));
        assert!(!bounds.covered(&row, &[vec![!a]]));
        assert!(!bounds.covered(&[true, false], &[vec![a]]));
        assert!(!bounds.covered(&row, &[]));
    }

    #[test]
    fn correlated_samples_refute_the_mismatch_but_must_be_inductive() {
        let mut ts = Transys::new();
        let input = ts.new_var();
        ts.add_input(input);
        let phase = ts.new_var();
        let x = ts.new_var();
        let y = ts.new_var();
        let err = ts.new_var();
        ts.add_latch(phase, Some(Lit::FALSE), !phase.lit());
        ts.add_latch(x, Some(Lit::FALSE), input.lit());
        ts.add_latch(y, Some(Lit::FALSE), input.lit());
        let mismatch = ts.rel.new_xor(x.lit(), y.lit());
        ts.add_latch(err, Some(Lit::FALSE), mismatch);
        ts.bad.push(err.lit());
        // Neither bit is constant, but each of 00 and 11 rules out XOR.
        let samples = Samples {
            predicates: vec![phase.lit()],
            prefix: 1,
            rows: [true, false]
                .into_iter()
                .map(|p| {
                    (
                        vec![p],
                        vec![vec![!x.lit(), !y.lit()], vec![x.lit(), y.lit()]],
                    )
                })
                .collect(),
        };
        // Interrupt at every checkpoint, including the final base check
        // after new gates have been appended. A retry must reuse their IDs.
        let calls = std::cell::Cell::new(0);
        let mut proof = ts.clone();
        let count = || {
            calls.set(calls.get() + 1);
            false
        };
        let mut shared = ts.clone();
        samples
            .expand(&mut shared, &[], 0, Strategy::Shared, || false)
            .unwrap();
        assert!(shared.rel.num_var() > ts.rel.num_var());
        assert!(samples.close(&mut proof, false, count).is_some());
        assert!(proof.rel.num_var() > ts.rel.num_var());
        let original = serde_json::to_vec(&ts).unwrap();
        for limit in 1..=calls.get() {
            let n = std::cell::Cell::new(0);
            let cancel = || {
                n.set(n.get() + 1);
                n.get() >= limit
            };
            assert!(samples.close(&mut ts, false, cancel).is_none());
            assert_eq!(serde_json::to_vec(&ts).unwrap(), original);
        }
        let mut retry = ts.clone();
        samples.close(&mut retry, false, || false).unwrap();
        assert_eq!(retry.bad, proof.bad);
        assert!(retry.rel.clause().eq(proof.rel.clause()));
        ts.init.insert(x, Lit::TRUE);
        let initial_mismatch = serde_json::to_vec(&ts).unwrap();
        assert!(samples.close(&mut ts, false, || false).is_none());
        assert_eq!(serde_json::to_vec(&ts).unwrap(), initial_mismatch);
        ts.init.insert(x, Lit::FALSE);
        ts.next.insert(y, !input.lit());
        assert!(samples.close(&mut ts, false, || false).is_none());
    }

    #[test]
    fn a_partial_sample_cover_is_discarded() {
        let a = logicrs::Var::new(1).lit();
        let b = logicrs::Var::new(2).lit();
        let samples = [vec![!a, b], vec![a, b]];
        let mut calls = 0;
        let failed = cover_samples(&samples, |bits, split| {
            calls += 1;
            if split {
                assert_eq!(bits, &[b]);
                Some(vec![])
            } else {
                Some(bits.iter().copied().filter(|&l| l == !a).collect())
            }
        });
        assert_eq!(calls, 3);
        assert!(failed.is_none());
        let cover = cover_samples(&samples, |bits, _| Some(bits.to_vec()));
        assert_eq!(cover, Some(vec![vec![b]]));
    }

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
            rows.expand(
                &mut ts.clone(),
                &[control.lit()],
                0,
                Strategy::Separate,
                || false
            )
            .is_none()
        );
        assert!(
            rows.expand(
                &mut ts.clone(),
                &[!control.lit()],
                0,
                Strategy::Separate,
                || false
            )
            .is_some()
        );
        ts.init.insert(err, Lit::TRUE);
        assert!(
            rows.expand(&mut ts, &[!control.lit()], 0, Strategy::Separate, || false)
                .is_none()
        );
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
        assert!(rows.close(&mut ts, false, || false).is_none());
        ts.next.insert(control, Lit::FALSE);
        assert!(rows.close(&mut ts.clone(), false, || false).is_some());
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
                .map(|p| (vec![p], vec![vec![!data.lit()]]))
                .collect(),
        };
        // The guard alone cannot exclude any phase. The consensus bit
        // explains why the error is unreachable at both phases.
        assert!(rows.close(&mut ts.clone(), false, || false).is_some());
        assert!(rows.close(&mut ts, false, || true).is_none());
        ts.init.insert(data, Lit::TRUE);
        assert!(rows.close(&mut ts, false, || false).is_none());
        ts.init.insert(data, Lit::FALSE);
        ts.next.insert(data, i.lit());
        assert!(rows.close(&mut ts, false, || false).is_none());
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
        assert!(rows.close(&mut ts.clone(), false, || false).is_some());
        ts.next.insert(phase, !i.lit());
        assert!(rows.close(&mut ts, false, || false).is_none());
    }

    #[test]
    fn all_transitions_respect_the_returned_invariant_even_with_misleading_samples() {
        // Truth tables indexed by (input, data, phase). Try both values
        // of a guessed data bit, even when it disagrees with the reset.
        for strategy in [Strategy::Separate, Strategy::Folded, Strategy::Shared] {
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
                    rows: BTreeMap::from([(
                        vec![true],
                        vec![vec![data.lit().not_if(trial % 2 == 0)]],
                    )]),
                };
                let mut proof = ts;
                let Some(Outcome::Closed) = hints.expand(&mut proof, &[], 0, strategy, || false)
                else {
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

    #[test]
    fn a_proposed_range_must_hold_after_reset_and_on_reentry() {
        let mut ts = Transys::new();
        let input = ts.new_var();
        ts.add_input(input);
        let phase = ts.new_var();
        let err = ts.new_var();
        let word: Vec<_> = (0..32).map(|_| ts.new_var()).collect();
        let threshold = ts.rel.new_and([!word[0].lit(), word[20].lit()]);
        ts.add_latch(phase, Some(Lit::FALSE), threshold);
        ts.add_latch(err, Some(Lit::FALSE), phase.lit());
        for &v in &word {
            ts.add_latch(v, Some(Lit::FALSE), Lit::FALSE);
        }
        ts.bad.push(err.lit());
        // The sample suggests [-2000, 2000). A positive value with bit
        // 11 set raises the alarm in two steps.
        let sample = word
            .iter()
            .enumerate()
            .map(|(i, v)| v.lit().not_if(1500 >> (31 - i) & 1 == 0))
            .collect();
        let rows = Samples {
            predicates: vec![phase.lit()],
            prefix: 2,
            rows: BTreeMap::from([(vec![false], vec![sample])]),
        };
        let prove = |mut t: Transys| rows.expand(&mut t, &[], 0, Strategy::Ranges, || false);
        assert!(prove(ts.clone()).is_some());
        ts.init.insert(word[20], Lit::TRUE);
        assert!(prove(ts.clone()).is_none());
        ts.init.insert(word[20], Lit::FALSE);
        ts.next.insert(word[20], input.lit());
        assert!(prove(ts).is_none());
    }

    #[test]
    fn failed_interval_retry_can_still_prove_a_split_bit_cover() {
        let mut ts = Transys::new();
        let phase = ts.new_var();
        let err = ts.new_var();
        let word: Vec<_> = (0..32).map(|_| ts.new_var()).collect();
        // Stable low bits 00 and 11 are safe. Their numeric interval
        // includes 01 and 10, so a magnitude alone cannot prove safety.
        let mismatch = ts.rel.new_xor(word[30].lit(), word[31].lit());
        ts.add_latch(phase, Some(Lit::FALSE), mismatch);
        ts.add_latch(err, Some(Lit::FALSE), phase.lit());
        for (i, &v) in word.iter().enumerate() {
            ts.add_latch(v, Some(Lit::constant((1500 >> (31 - i)) & 1 != 0)), v.lit());
        }
        ts.bad.push(err.lit());
        let samples = [1500, 1503]
            .into_iter()
            .map(|x| {
                word.iter()
                    .enumerate()
                    .map(|(i, v)| v.lit().not_if(x >> (31 - i) & 1 == 0))
                    .collect()
            })
            .collect();
        let rows = Samples {
            predicates: vec![phase.lit()],
            prefix: 2,
            rows: BTreeMap::from([(vec![false], samples)]),
        };
        assert!(matches!(
            rows.expand(&mut ts.clone(), &[], 0, Strategy::Probe, || false),
            Some(Outcome::SplitWord)
        ));
        assert!(
            rows.expand(&mut ts.clone(), &[], 0, Strategy::Ranges, || false)
                .is_none()
        );
        let mut original = ts.clone();
        assert!(matches!(
            rows.expand(&mut original, &[], 0, Strategy::Folded, || false),
            Some(Outcome::Closed)
        ));
        let mut proof = ts.clone();
        assert!(rows.close(&mut proof, true, || false).is_some());
        assert_eq!(proof.bad, original.bad);
        assert_eq!(proof.rel.max_var(), original.rel.max_var());
        ts.init.insert(word[31], Lit::TRUE);
        let initial = (ts.bad[0], ts.rel.max_var());
        assert!(rows.close(&mut ts, true, || false).is_none());
        assert_eq!(initial, (ts.bad[0], ts.rel.max_var()));
    }
}
