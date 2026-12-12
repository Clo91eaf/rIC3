//! Approximate states that can reach an error by expanding one target at a
//! time. Every possible predecessor is included in the next set. A spurious
//! predecessor can make the base case fail, never prove a false invariant.
use super::super::Prop;
use super::{Case, Query, Window, enumerate, value};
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
    pub(in crate::ic3::guided) fn new(ts: &Transys) -> Option<Self> {
        let prefix = ts.latch.len() % 32;
        if ts.bad.len() != 1
            || ts.init.len() != 2
            || !ts.constraint.is_empty()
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
        for (j, v) in ts.latch().skip(prefix).enumerate() {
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
        predicates.extend(ts.latch().take(prefix).map(|v| v.lit()));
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
        let mut proof = ts.clone();
        let mut queue = VecDeque::from([ts.bad[0]]);
        let guards = &self.predicates;
        for step in 0..32 {
            if stop() {
                return None;
            }
            let Some(target) = queue.pop_front() else {
                Window::new(&proof).base(1, &stop)?;
                return Some(BlProof::new(proof));
            };
            let window = Window::new(&proof);
            let query = Query::Predecessors {
                target,
                predicates: guards,
            };
            let mut found = BTreeSet::new();
            let cases = enumerate(&window, query, &stop, |vals, groups| {
                let row: Vec<_> = guards.iter().map(|&l| value(vals, l) > 0).collect();
                let sample = self.rows.get(&row).map(|(_, bits)| bits.as_slice());
                match window.check_case(vals, groups, sample, &stop)? {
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
}
