//! A sample can suggest a magnitude but cannot justify it. A range that
//! excludes an edge becomes a new, row-specific proof obligation.
use super::{CaDiCaL, Case, CaseMap, Lit, Satif, Transys, Var, idx, packed, value};
use std::collections::BTreeMap;

struct Bound {
    key: Lit,
    clauses: Vec<Vec<Lit>>,
}

impl Bound {
    // Bias the sign bit to compare signed values as unsigned. Complement
    // the entire word for the lower bound: !x < b iff x >= -b.
    fn new(proof: &mut Transys, word: &[Var], bound: u32, lower: bool) -> Self {
        let last = (1u32 << 31) + bound - 1;
        let mut prefix = vec![];
        let mut clauses = vec![];
        for (k, v) in word.iter().enumerate() {
            let l = v.lit().not_if((k == 0) ^ lower);
            if last >> (31 - k) & 1 == 0 {
                let mut clause = prefix.clone();
                clause.push(!l);
                clauses.push(clause);
            } else {
                prefix.push(!l);
            }
        }
        let terms: Vec<_> = clauses
            .iter()
            .map(|c| proof.rel.new_or(c.iter().copied()))
            .collect();
        let key = proof.rel.new_and(terms);
        Self { key, clauses }
    }
}

struct Interval {
    index: usize,
    word: Vec<Var>,
    magnitude: i32,
    bounds: [Bound; 2],
}

#[derive(Default)]
pub(super) struct Ranges(Vec<Interval>);

impl Ranges {
    // Use the same eligibility test for scheduling and for the actual
    // proposal. A word absent from the proposal cannot motivate a retry.
    fn magnitudes(
        proof: &Transys,
        prefix: usize,
        rows: &BTreeMap<Vec<bool>, Vec<Vec<Lit>>>,
    ) -> impl Iterator<Item = (usize, u32)> + use<> {
        let mut maxima = vec![0u32; proof.latch.len().saturating_sub(prefix) / 32];
        for sample in rows.values().flatten() {
            for (m, word) in maxima.iter_mut().zip(sample.chunks_exact(32)) {
                let x = word
                    .iter()
                    .fold(0i32, |n, l| (n << 1) | i32::from(l.polarity()));
                *m = (*m).max(if x < 0 { !x as u32 } else { x as u32 });
            }
        }

        maxima.into_iter().enumerate().filter_map(|(index, m)| {
            if !(1000..1_000_000).contains(&m) {
                return None;
            }
            let scale = 10u32.pow(m.ilog10());
            Some((index, (m + 1).div_ceil(scale) * scale))
        })
    }

    pub(super) fn covers_one_word(
        proof: &Transys,
        prefix: usize,
        rows: &BTreeMap<Vec<bool>, Vec<Vec<Lit>>>,
        cubes: &[Vec<Lit>],
    ) -> bool {
        cubes.len() > 1
            && Self::magnitudes(proof, prefix, rows).any(|(index, _)| {
                let start = prefix + 32 * index;
                let word = &proof.latch[start..start + 32];
                cubes.iter().flatten().all(|l| word.contains(&l.var()))
            })
    }

    pub(super) fn propose(
        proof: &mut Transys,
        prefix: usize,
        rows: &BTreeMap<Vec<bool>, Vec<Vec<Lit>>>,
    ) -> Option<Self> {
        let mut intervals = vec![];
        for (index, bound) in Self::magnitudes(proof, prefix, rows) {
            let start = prefix + 32 * index;
            let word = proof.latch[start..start + 32].to_vec();
            let bounds = [true, false].map(|lower| Bound::new(proof, &word, bound, lower));
            intervals.push(Interval {
                index,
                word,
                magnitude: bound as i32,
                bounds,
            });
        }
        (!intervals.is_empty()).then_some(Self(intervals))
    }

    // Keep range assumptions out of the unconditional refutation cache.
    // If ordinary SAT runs out of conflicts, specialize a word at a time.
    pub(super) fn refute(
        &self,
        solver: &mut CaDiCaL,
        base: &[Lit],
        vals: &[i8],
        map: &mut CaseMap,
        mut order: Vec<(u32, usize)>,
        stop: &impl Fn() -> bool,
    ) -> Option<Case> {
        let mut query = base.to_vec();
        let mut keys = vec![];
        for interval in &self.0 {
            for bound in &interval.bounds {
                let act = solver.new_var().lit();
                for c in &bound.clauses {
                    let mut clause = vec![!act];
                    for &l in c {
                        let a = match value(vals, l) {
                            1 => Lit::TRUE,
                            -1 => Lit::FALSE,
                            _ => {
                                let i = idx(l);
                                if map.vars[i].is_constant() {
                                    map.bind(i, solver.new_var());
                                }
                                map.vars[i].lit().not_if(!l.polarity())
                            }
                        };
                        clause.push(a);
                    }
                    solver.add_clause(&clause);
                }
                query.push(act);
                keys.push((bound.key, act));
            }
        }
        // Give cheap conflicts the first chance to produce a small core.
        // A stalled search can often be settled by projecting just one
        // word. If that fails, resume the original query with the remaining
        // conflicts, keeping the learned clauses from both attempts.
        const BUDGET: i32 = 1800;
        const FIRST: i32 = 768;
        let can_project = solver.num_var() <= 50_000
            && order
                .iter()
                .any(|&(_, j)| self.0.iter().any(|r| r.index == j));
        let limits: &[i32] = if can_project {
            &[FIRST, BUDGET - FIRST]
        } else {
            &[BUDGET]
        };
        for &limit in limits {
            if stop() {
                return None;
            }
            match solver.solve_limited(&query, limit) {
                Some(false) => {
                    let core: Vec<_> = keys
                        .iter()
                        .filter_map(|&(l, a)| solver.unsat_has(a).then_some(l))
                        .collect();
                    return Some(if core.is_empty() {
                        Case::Excluded
                    } else {
                        Case::Possible(vec![core])
                    });
                }
                Some(true) => return None,
                None if !can_project || stop() => return None,
                None => (),
            }
            if let Some(case) = self.project(solver, base, vals, map, &mut order, stop) {
                return Some(case);
            }
        }
        None
    }

    pub(super) fn project(
        &self,
        solver: &mut CaDiCaL,
        base: &[Lit],
        vals: &[i8],
        map: &CaseMap,
        order: &mut [(u32, usize)],
        stop: &impl Fn() -> bool,
    ) -> Option<Case> {
        let cnf = solver.clauses();
        order.sort_unstable_by(|a, b| b.cmp(a));
        for &(_, j) in order.iter() {
            if stop() {
                return None;
            }
            let Some(interval) = self.0.iter().find(|r| r.index == j) else {
                continue;
            };
            let mut n = solver.num_var();
            let word: Vec<_> = interval
                .word
                .iter()
                .map(|&v| {
                    let i = usize::from(v);
                    match vals[i] {
                        // A low bit can be absent from both the cone and
                        // the comparator. Give it a free local symbol.
                        0 if map.vars[i].is_constant() => {
                            n += 1;
                            Var::new(n).lit()
                        }
                        0 => map.vars[i].lit(),
                        b => Lit::constant(b > 0),
                    }
                })
                .collect();
            match packed::project(n, &cnf, base, &word, interval.magnitude, stop) {
                Some(packed::Outcome::Conflict) => (),
                Some(packed::Outcome::Units(bits)) if !bits.is_empty() => {
                    let mut query = base.to_vec();
                    query.extend(bits);
                    if solver.solve_limited(&query, 250) != Some(false) {
                        continue;
                    }
                }
                _ => continue,
            }
            // The branch already implies any fixed sign. Only the bound
            // on the remaining side is needed in that case.
            let [lo, hi] = interval.bounds.each_ref().map(|b| b.key);
            let core = match word[0].try_constant() {
                Some(true) => vec![lo],
                Some(false) => vec![hi],
                None => vec![lo, hi],
            };
            return Some(Case::Possible(vec![core]));
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::Prop;
    use super::*;
    use crate::transys::TransysIf;

    #[test]
    fn clause_and_proof_encodings_match_signed_comparison() {
        let mut ts = Transys::new();
        let word: Vec<_> = (0..32).map(|_| ts.new_var()).collect();
        for bound in [1000, 100_000, 600_000, 1_000_000] {
            for lower in [true, false] {
                let b = Bound::new(&mut ts, &word, bound as u32, lower);
                let mut p = Prop::new(&ts);
                for x in [
                    i32::MIN,
                    -bound - 1,
                    -bound,
                    -1,
                    0,
                    bound - 1,
                    bound,
                    i32::MAX,
                ] {
                    let expected = if lower { x >= -bound } else { x < bound };
                    p.reset();
                    for (i, v) in word.iter().enumerate() {
                        p.set(v.lit().not_if(x >> (31 - i) & 1 == 0));
                    }
                    assert_eq!(p.eval(b.key, 0) > 0, expected);
                    assert_eq!(
                        b.clauses
                            .iter()
                            .all(|c| c.iter().any(|&l| p.eval(l, 0) > 0)),
                        expected
                    );
                }
            }
        }
    }

    #[test]
    fn projection_before_comparators_keeps_the_bound_conditional() {
        let mut ts = Transys::new();
        let word: Vec<_> = (0..32).map(|_| ts.new_var()).collect();
        let bounds = [true, false].map(|lower| Bound::new(&mut ts, &word, 2048, lower));
        let upper = bounds[1].key;
        let ranges = Ranges(vec![Interval {
            index: 0,
            word: word.clone(),
            magnitude: 2048,
            bounds,
        }]);
        let mut solver = CaDiCaL::focused();
        solver.new_var_to(Var::CONST);
        solver.add_clause(&[Lit::TRUE]);
        let guard = solver.new_var().lit();
        let high = solver.new_var().lit();
        solver.add_clause(&[!guard, high]);

        // Only the sign and bit 11 are known. All other word bits are
        // absent from the SAT instance until the comparators are added.
        let mut vals = vec![0; idx(word[31].lit()) + 1];
        vals[idx(word[0].lit())] = -1;
        let mut map = CaseMap::default();
        map.reset(vals.len());
        map.bind(idx(word[20].lit()), high.var());
        let mut order = [(32, 1), (64, 0)];
        let result = ranges.project(&mut solver, &[guard], &vals, &map, &mut order, &|| false);
        let Some(Case::Possible(cover)) = result else {
            panic!("expected a conditional range obligation")
        };
        assert_eq!(cover, vec![vec![upper]]);
        assert_eq!(solver.solve_limited(&[guard], 100), Some(true));

        // A failed projection must leave a different branch free to solve.
        assert!(
            ranges
                .project(&mut solver, &[!guard], &vals, &map, &mut order, &|| false)
                .is_none()
        );
        assert_eq!(solver.solve_limited(&[!guard, !high], 100), Some(true));
    }

    #[test]
    fn resumed_search_keeps_branch_assumptions_and_range_obligations() {
        let mut ts = Transys::new();
        let word: Vec<_> = (0..32).map(|_| ts.new_var()).collect();
        let bounds = [true, false].map(|lower| Bound::new(&mut ts, &word, 2048, lower));
        let upper = bounds[1].key;
        let ranges = Ranges(vec![Interval {
            index: 0,
            word: word.clone(),
            magnitude: 2048,
            bounds,
        }]);
        for needs_bound in [false, true] {
            let mut solver = CaDiCaL::focused();
            solver.new_var_to(Var::CONST);
            solver.add_clause(&[Lit::TRUE]);
            let guard = solver.new_var().lit();
            let high = solver.new_var().lit();
            let free: Vec<_> = (0..10).map(|_| solver.new_var().lit()).collect();
            // Block all 1024 assignments to independent inputs. Projection
            // on the word alone cannot see this contradiction. The second
            // instance permits an escape when bit 11 is set.
            for mask in 0..1024 {
                let mut clause = vec![!guard];
                if needs_bound {
                    clause.push(high);
                }
                for (i, &x) in free.iter().enumerate() {
                    clause.push(x.not_if(mask & (1 << i) != 0));
                }
                solver.add_clause(&clause);
            }
            let mut map = CaseMap::default();
            let mut vals = vec![0; idx(word[31].lit()) + 1];
            vals[idx(word[0].lit())] = -1;
            map.reset(vals.len());
            map.bind(idx(word[20].lit()), high.var());
            let result = ranges.refute(
                &mut solver,
                &[guard],
                &vals,
                &mut map,
                vec![(1, 0)],
                &|| false,
            );
            if needs_bound {
                let Some(Case::Possible(cover)) = result else {
                    panic!()
                };
                assert_eq!(cover, vec![vec![upper]]);
                assert_eq!(solver.solve_limited(&[guard, high], 100), Some(true));
            } else {
                assert!(matches!(result, Some(Case::Excluded)));
            }
            assert_eq!(solver.solve_limited(&[!guard], 100), Some(true));
        }
    }

    #[test]
    fn only_split_covers_on_a_proposed_word_trigger_projection() {
        let mut ts = Transys::new();
        let control = ts.new_var();
        ts.add_latch(control, Some(Lit::FALSE), Lit::FALSE);
        let mut data = vec![];
        for _ in 0..64 {
            let v = ts.new_var();
            ts.add_latch(v, Some(Lit::FALSE), v.lit());
            data.push(v.lit());
        }
        let mut sample: Vec<_> = data.iter().map(|&l| !l).collect();
        sample[21] = data[21]; // 1024 in the first word, zero in the second.
        let rows = BTreeMap::from([(vec![false], vec![sample])]);
        let trigger = |a: &[Vec<Lit>]| Ranges::covers_one_word(&ts, 1, &rows, a);
        assert!(trigger(&[vec![data[0]], vec![!data[1]]]));
        assert!(!trigger(&[]));
        assert!(!trigger(&[vec![data[0], data[1]]]));
        assert!(!trigger(&[vec![data[0]], vec![data[32]]]));
        assert!(!trigger(&[vec![data[32]], vec![data[33]]]));
        assert!(!trigger(&[vec![data[2]], vec![control.lit()]]));
    }
}
