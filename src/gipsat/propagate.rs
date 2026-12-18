use super::{
    DagCnfSolver,
    cdb::{CREF_NONE, CRef, Clause},
};
use logicrs::{Lbool, Lit, LitMap, Var};

#[derive(Clone, Copy, Debug, Default)]
pub struct Watcher {
    pub clause: CRef,
    pub blocker: Lit,
}

impl Watcher {
    #[inline]
    pub fn new(clause: CRef, blocker: Lit) -> Self {
        Self { clause, blocker }
    }
}

/// Each literal owns a segment in a shared watch array. Offsets survive
/// reallocations while propagation grows a different list. Within each
/// segment we preserve the original append and swap-remove order.
#[derive(Default, Clone, Copy)]
struct List {
    start: u32,
    len: u32,
    capacity: u32,
}

#[derive(Default, Clone)]
pub struct Watchers {
    lists: LitMap<List>,
    pool: Vec<Watcher>,
    // Free segments by log2(capacity). An empty list initially owns no space.
    free: [Vec<u32>; 32],
}

impl Watchers {
    // Propagation consumes the trail in insertion order. Hint the first
    // cache line when scheduling a literal, before processing earlier
    // implications. No pointer is retained if the pool moves.
    #[cfg(target_arch = "x86_64")]
    #[inline]
    pub(super) fn prefetch(&self, key: Lit) {
        use std::arch::x86_64::{_MM_HINT_T0, _mm_prefetch};

        if let Some(first) = self.pool.get(self.lists[key].start as usize) {
            // SAFETY: x86-64 supports SSE and first is a live pool entry.
            unsafe { _mm_prefetch(std::ptr::from_ref(first).cast(), _MM_HINT_T0) }
        }
    }

    #[inline]
    pub fn extend_to(&mut self, var: Var) {
        self.lists.extend_to(var)
    }

    #[inline]
    fn push(&mut self, key: Lit, watcher: Watcher) {
        if self.lists[key].len == self.lists[key].capacity {
            self.grow(key);
        }
        let list = &mut self.lists[key];
        self.pool[(list.start + list.len) as usize] = watcher;
        list.len += 1;
    }

    #[cold]
    fn grow(&mut self, key: Lit) {
        let list = &mut self.lists[key];
        let capacity = list.capacity.max(1).checked_mul(2).unwrap();
        let bucket = capacity.trailing_zeros() as usize;
        let start = self.free[bucket].pop().unwrap_or_else(|| {
            let start = u32::try_from(self.pool.len()).unwrap();
            self.pool.resize(
                start.checked_add(capacity).unwrap() as usize,
                Watcher::default(),
            );
            start
        });
        if list.capacity != 0 {
            self.pool.copy_within(
                list.start as usize..(list.start + list.len) as usize,
                start as usize,
            );
            self.free[bucket - 1].push(list.start);
        }
        list.start = start;
        list.capacity = capacity;
    }

    #[inline]
    pub fn attach(&mut self, cref: CRef, cls: Clause) {
        self.push(!cls[0], Watcher::new(cref, cls[1]));
        self.push(!cls[1], Watcher::new(cref, cls[0]));
    }

    #[inline]
    fn swap_remove(&mut self, key: Lit, index: u32) {
        let list = &mut self.lists[key];
        debug_assert!((list.start..list.start + list.len).contains(&index));
        list.len -= 1;
        self.pool[index as usize] = self.pool[(list.start + list.len) as usize];
    }

    pub fn detach(&mut self, cref: CRef, cls: Clause) {
        for key in [!cls[0], !cls[1]] {
            let list = self.lists[key];
            for i in (list.start..list.start + list.len).rev() {
                if self.pool[i as usize].clause == cref {
                    self.swap_remove(key, i);
                    break;
                }
            }
        }
    }

    pub fn relocate(&mut self, mut relocate: impl FnMut(CRef) -> CRef) {
        for list in self.lists.iter() {
            for w in &mut self.pool[list.start as usize..(list.start + list.len) as usize] {
                w.clause = relocate(w.clause);
            }
        }
    }
}

impl DagCnfSolver {
    #[inline]
    fn orient_conflict(&self, cid: CRef, p: Lit) {
        // Preserve the ordinary visitation order for VSIDS bumps unless
        // this search explicitly requests the stored literal order.
        if !self.keep_binary_order {
            let mut clause = self.cdb.get(cid);
            if clause[0] == !p {
                clause.swap(0, 1);
            }
        }
    }

    #[inline]
    pub(super) fn propagate_inner<const LOCAL: bool>(&mut self) -> CRef {
        while self.propagated < self.trail.len() as u32 {
            let p = self.trail[self.propagated];
            self.propagated += 1;
            let list = self.watchers.lists[p];
            let mut w = list.start;
            let mut end = w + list.len;
            'next_cls: while w < end {
                let Watcher {
                    clause: cid,
                    blocker,
                } = self.watchers.pool[w as usize];
                let v = self.domain.watch::<LOCAL>(blocker);
                if v.skip() {
                    w += 1;
                    continue;
                }
                // For an original binary clause, the blocker is always
                // the only other literal. Avoid fetching the clause body
                // and orient the reason lazily during conflict analysis.
                if cid.binary() {
                    if v.is_false() {
                        self.orient_conflict(cid, p);
                        self.watchers.lists[p].len = end - list.start;
                        return cid;
                    }
                    self.assign(blocker, cid);
                    w += 1;
                    continue;
                }
                let mut cref = self.cdb.get(cid);
                if cref[0] == !p {
                    cref.swap(0, 1);
                }
                let cref0 = cref[0];
                if cref0 != blocker {
                    let v = self.domain.watch::<LOCAL>(cref0);
                    if v.skip() {
                        self.watchers.pool[w as usize].blocker = cref0;
                        w += 1;
                        continue;
                    }
                }
                let cref_len = cref.len();
                for i in 2..cref_len {
                    let lit = cref[i];
                    if !self.domain.watch::<false>(lit).is_false() {
                        cref.swap(1, i);
                        end -= 1;
                        self.watchers.pool[w as usize] = self.watchers.pool[end as usize];
                        debug_assert_ne!(!cref[1], p);
                        self.watchers.push(!cref[1], Watcher::new(cid, cref0));
                        continue 'next_cls;
                    }
                }
                self.watchers.pool[w as usize].blocker = cref0;
                if self.domain.watch::<false>(cref0).is_false() {
                    self.watchers.lists[p].len = end - list.start;
                    return cid;
                }
                self.assign(cref0, cid);
                w += 1;
            }
            self.watchers.lists[p].len = end - list.start;
        }
        CREF_NONE
    }

    #[inline]
    pub(super) fn propagate(&mut self) -> CRef {
        if self.highest_level() == 0 {
            self.propagate_inner::<false>()
        } else {
            self.propagate_inner::<true>()
        }
    }

    pub(super) fn flip_to_none_inner(&mut self, var: Var) -> bool {
        if self.assignment[var].level == 0 {
            return false;
        }
        let l = var.lit();
        let l = match self.domain.v(l) {
            Lbool::TRUE => l,
            Lbool::FALSE => !l,
            _ => return true,
        };
        self.domain.set_none(var);
        let list = self.watchers.lists[!l];
        let mut w = list.start;
        'next_cls: while w < list.start + self.watchers.lists[!l].len {
            let cid = self.watchers.pool[w as usize].clause;
            let mut cref = self.cdb.get(cid);
            if cref[0] == l {
                cref.swap(0, 1);
            }
            debug_assert!(cref[1] == l);
            let new_watcher = Watcher::new(cid, cref[0]);
            let v = self.domain.v(cref[0]);
            if v == Lbool::TRUE || (v != Lbool::FALSE && !self.domain.has(cref[0].var())) {
                self.watchers.pool[w as usize].blocker = cref[0];
                w += 1;
                continue;
            }
            for i in 2..cref.len() {
                let lit = cref[i];
                let v = self.domain.v(lit);
                if v.is_true() || (v.is_none() && !self.domain.has(lit.var())) {
                    cref.swap(1, i);
                    self.watchers.swap_remove(!l, w);
                    self.watchers.push(!cref[1], new_watcher);
                    continue 'next_cls;
                }
            }
            self.domain.set(l);
            return false;
        }
        true
    }
}

#[cfg(test)]
mod tests {
    use super::{CRef, Watcher, Watchers};
    use crate::gipsat::DagCnfSolver;
    use logicrs::{DagCnf, Lit, LitVec, satif::Satif};

    #[test]
    fn watch_segments_are_reused_and_only_live_entries_are_relocated() {
        let mut dc = DagCnf::default();
        let a = dc.new_var().lit();
        let b = dc.new_var().lit();
        let mut watches = Watchers::default();
        watches.extend_to(b.var());
        for i in 0..2 {
            watches.push(a, Watcher::new(CRef::from(i), b));
        }
        let old_start = watches.lists[a].start;
        watches.push(a, Watcher::new(CRef::from(2), !b));
        watches.push(!a, Watcher::new(CRef::from(3), !b));
        assert_eq!(watches.lists[!a].start, old_start);
        watches.swap_remove(a, watches.lists[a].start);
        for i in 4..100 {
            watches.push(b, Watcher::new(CRef::from(i), a));
        }
        let mut seen = Vec::new();
        watches.relocate(|id| {
            seen.push(id);
            CRef::from(100 + seen.len())
        });
        assert_eq!(seen.len(), 99);
        assert!(!seen.contains(&CRef::from(0)));
        for i in 1..100 {
            assert!(seen.contains(&CRef::from(i)));
        }
        let first = watches.lists[a].start as usize;
        assert_eq!(watches.pool[first].blocker, !b);
        assert_eq!(watches.pool[first + 1].blocker, b);
        assert_eq!(watches.pool[old_start as usize].blocker, !b);
    }

    #[test]
    fn clearing_a_root_activation_preserves_the_last_decision_phase() {
        let mut dc = DagCnf::default();
        dc.new_var();
        for polarity in [false, true] {
            let mut s = DagCnfSolver::new(&dc);
            let act = s.constrain_act;
            s.new_level();
            s.assign(Lit::new(act, polarity), super::CREF_NONE);
            s.backtrack(0, false);

            // A temporary conflict can leave a negative activation at level 0.
            // Cleaning that unit is not a backtrack and must not resave it.
            s.assign(!act.lit(), super::CREF_NONE);
            s.clean_temporary();
            s.domain.insert(act);
            s.vsids.push(act);
            assert!(s.decide());
            assert_eq!(s.sat_value(act.lit()), Some(polarity));
        }
    }

    #[test]
    fn temporary_conflict_does_not_skip_the_next_root_unit() {
        let mut dc = DagCnf::default();
        let [a, b] = std::array::from_fn(|_| dc.new_var().lit());
        let mut s = DagCnfSolver::new(&dc);
        s.add_clause(&[!a, b]);
        // Arrange for the first query after the new unit to simplify
        // permanent clauses. Dropping an unpropagated implication here
        // used to make !b spuriously satisfiable in release builds.
        for _ in 0..99 {
            assert!(s.solve(&[a]));
        }
        assert!(!s.solve_with_constraint(&[], vec![LitVec::from(b), LitVec::from(!b)]));
        s.add_clause(&[a]);
        assert_eq!(s.assert_value(b), Some(true));
        assert!(!s.solve(&[!b]));
        assert!(s.solve(&[b]));
    }

    #[test]
    fn removing_activation_preserves_pending_propagation() {
        let mut dc = DagCnf::default();
        let [a, b] = std::array::from_fn(|_| dc.new_var().lit());
        for processed in [false, true] {
            let mut s = DagCnfSolver::new(&dc);
            s.add_clause(&[!a, b]);
            s.assign(!s.constrain_act.lit(), super::CREF_NONE);
            if processed {
                assert_eq!(s.propagate(), super::CREF_NONE);
            }
            s.assign(a, super::CREF_NONE);
            s.clean_temporary();
            assert_eq!(s.propagate(), super::CREF_NONE);
            assert_eq!(s.sat_value(b), Some(true));
        }
    }

    #[test]
    fn incremental_constraints_match_exhaustive_search_across_simplification() {
        let mut dc = DagCnf::default();
        let x: [Lit; 6] = std::array::from_fn(|_| dc.new_var().lit());
        let mut seed = 17091021u32;
        let mut pick = || {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            x[((seed >> 12) as usize) % x.len()].not_if(seed >> 31 != 0)
        };
        for trial in 0..48 {
            let mut s = DagCnfSolver::new(&dc);
            let mut permanent = Vec::new();
            for i in 0..(trial % 13 + 1) {
                let mut clause = vec![pick(), pick()];
                if i % 2 == 0 {
                    clause.push(pick());
                }
                s.add_clause(&clause);
                permanent.push(clause);
            }
            for i in 0..140 {
                if i % 37 == 31 || i == 100 {
                    let clause = if i == 100 {
                        vec![pick()]
                    } else {
                        vec![pick(), pick()]
                    };
                    s.add_clause(&clause);
                    permanent.push(clause);
                }
                let mut temporary: Vec<LitVec> = (0..((i + trial) % 4))
                    .map(|j| (0..1 + ((i + 2 * j) % 3)).map(|_| pick()).collect())
                    .collect();
                if i == 99 {
                    temporary = vec![LitVec::from(x[0]), LitVec::from(!x[0])];
                }
                let assumptions: Vec<_> = (0..i % 3).map(|_| pick()).collect();
                let sat = |assumptions: &[Lit]| {
                    (0..64u32).any(|m| {
                        let holds =
                            |&l: &Lit| ((m >> (usize::from(l.var()) - 1)) & 1 == 1) == l.polarity();
                        assumptions.iter().all(holds)
                            && permanent.iter().all(|c| c.iter().any(holds))
                            && temporary.iter().all(|c| c.iter().any(holds))
                    })
                };
                let result = s.solve_with_constraint(&assumptions, temporary.clone());
                assert_eq!(result, sat(&assumptions), "trial {trial}, round {i}");
                if !result {
                    let core: Vec<_> = assumptions
                        .into_iter()
                        .filter(|l| s.unsat_has(*l))
                        .collect();
                    assert!(!sat(&core), "trial {trial}, round {i}");
                }
            }
        }
    }

    #[test]
    fn empty_assumptions_still_require_decisions() {
        let mut dc = DagCnf::default();
        let [a, b] = std::array::from_fn(|_| dc.new_var().lit());
        let mut s = DagCnfSolver::new(&dc);
        for c in [[a, b], [!a, b], [a, !b]] {
            s.add_clause(&c);
        }
        assert!(s.solve(&[]));
        assert_eq!(s.sat_value(a), Some(true));
        assert_eq!(s.sat_value(b), Some(true));
        s.add_clause(&[!a, !b]);
        assert!(!s.solve(&[]));

        // No units or previous learned clauses to expose the conflict.
        let mut fresh = DagCnfSolver::new(&dc);
        for c in [[a, b], [!a, b], [a, !b], [!a, !b]] {
            fresh.add_clause(&c);
        }
        assert!(!fresh.solve(&[]));
    }

    #[test]
    fn live_reason_moves_without_changing_the_decision_level() {
        use super::CREF_NONE;
        use crate::gipsat::ClauseKind;

        let mut dc = DagCnf::default();
        let [a, b, c] = std::array::from_fn(|_| dc.new_var().lit());
        let mut s = DagCnfSolver::new(&dc);
        // Leave a hole before the binary reason so collection must move it.
        for _ in 0..4 {
            s.attach_clause(&[a, b, c], ClauseKind::Temporary);
        }
        s.clean_temporary();
        s.add_clause(&[!a, b]);
        s.new_level();
        s.assign(a, CREF_NONE);
        assert_eq!(s.propagate(), CREF_NONE);
        let old = s.assignment[b].reason;
        assert!(old.binary() && old != CREF_NONE);
        s.garbage_collect();
        let moved = s.assignment[b];
        assert_ne!(moved.reason, old);
        assert!(s.locked(moved.reason));
        assert_eq!(moved.level, 1);
        assert_eq!(s.assignment[a].reason, CREF_NONE);

        // Reuse the same slot for a decision at a different level.
        s.backtrack(0, false);
        s.new_level();
        s.assign(c, CREF_NONE);
        s.new_level();
        s.assign(!b, CREF_NONE);
        assert_eq!(s.propagate(), CREF_NONE);
        assert_eq!(s.assignment[b].level, 2);
        assert_eq!(s.assignment[b].reason, CREF_NONE);
        assert_eq!(s.assignment[a].reason, moved.reason);
    }

    #[test]
    fn binary_implications_in_both_directions_after_relocation() {
        let mut dc = DagCnf::default();
        let [a, b, c, d, e] = std::array::from_fn(|_| dc.new_var().lit());
        let mut s = DagCnfSolver::new(&dc);
        for clause in [[!a, b], [!b, c], [!c, d], [!e, !d]] {
            s.add_clause(&clause);
        }
        for _ in 0..2 {
            for assumptions in [[a, e], [e, a], [a, !c], [!c, a], [b, !d], [!d, b]] {
                assert!(!s.solve(&assumptions));
                assert!(assumptions.iter().all(|&l| s.unsat_has(l)));
                assert!(s.solve(&assumptions[..1]));
            }
            for _ in 0..32 {
                let temporary = s.attach_clause(&[a, b, c], crate::gipsat::ClauseKind::Temporary);
                assert!(!temporary.binary());
            }
            s.clean_temporary();
            s.garbage_collect();
        }
    }

    #[test]
    fn compare_mixed_clauses_and_assumption_cores_with_exhaustive_search() {
        let mut dc = DagCnf::default();
        let x: [Lit; 7] = std::array::from_fn(|_| dc.new_var().lit());
        let mut seed = 176918129u32;
        let mut pick = || {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            x[((seed >> 12) as usize) % 7].not_if(seed >> 31 != 0)
        };
        for trial in 0..48 {
            let mut s = DagCnfSolver::new(&dc);
            s.keep_binary_order = trial % 2 != 0;
            let clauses: Vec<_> = (0..18)
                .map(|i| {
                    let mut clause = vec![pick(), pick()];
                    if i % 2 == 0 {
                        clause.push(pick());
                    }
                    s.add_clause(&clause);
                    clause
                })
                .collect();
            let sat = |assumptions: &[Lit]| {
                (0u32..128).any(|m| {
                    let holds =
                        |&l: &Lit| ((m >> (usize::from(l.var()) - 1)) & 1 == 1) == l.polarity();
                    assumptions.iter().all(holds) && clauses.iter().all(|c| c.iter().any(holds))
                })
            };
            assert_eq!(s.solve(&[]), sat(&[]));
            for a in x.into_iter().flat_map(|l| [l, !l]) {
                for b in x.into_iter().flat_map(|l| [l, !l]) {
                    let expected = sat(&[a, b]);
                    assert_eq!(s.solve(&[a, b]), expected);
                    if !expected {
                        let core: Vec<_> = [a, b].into_iter().filter(|&l| s.unsat_has(l)).collect();
                        assert!(!sat(&core));
                    }
                }
            }
            assert_eq!(s.solve(&[]), sat(&[]));
        }
    }
}
