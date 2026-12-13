use super::{
    DagCnfSolver,
    cdb::{CREF_NONE, CRef, Clause},
};
use giputils::gvec::Gvec;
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

#[derive(Default, Clone)]
pub struct Watchers {
    pub wtrs: LitMap<Gvec<Watcher>>,
}

impl Watchers {
    #[inline]
    pub fn extend_to(&mut self, var: Var) {
        self.wtrs.extend_to(var)
    }

    #[inline]
    pub fn attach(&mut self, cref: CRef, cls: Clause) {
        self.wtrs[!cls[0]].push(Watcher::new(cref, cls[1]));
        self.wtrs[!cls[1]].push(Watcher::new(cref, cls[0]));
    }

    #[inline]
    pub fn detach(&mut self, cref: CRef, cls: Clause) {
        for l in 0..2 {
            let l = cls[l];
            for i in (0..self.wtrs[!l].len()).rev() {
                if self.wtrs[!l][i].clause == cref {
                    self.wtrs[!l].swap_remove(i);
                    break;
                }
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
    fn propagate_full(&mut self) -> CRef {
        while self.propagated < self.trail.len() as u32 {
            let p = self.trail[self.propagated];
            self.propagated += 1;
            let mut w = 0;
            let wtrs_p_vec = &mut self.watchers.wtrs[p] as *mut Gvec<Watcher>;
            let wtrs_p_dat = unsafe { (*wtrs_p_vec).as_mut_ptr() };
            let mut wtrs_p_len = unsafe { (*wtrs_p_vec).len() };
            'next_cls: while w < wtrs_p_len {
                let blocker = unsafe { (*wtrs_p_dat.add(w)).blocker };
                let v = self.value.v(blocker);
                if v == Lbool::TRUE {
                    w += 1;
                    continue;
                }
                let cid = unsafe { (*wtrs_p_dat.add(w)).clause };
                // For an original binary clause, the blocker is always
                // the only other literal. Avoid fetching the clause body
                // and orient the reason lazily during conflict analysis.
                if cid.binary() {
                    if v.is_false() {
                        self.orient_conflict(cid, p);
                        unsafe {
                            (*wtrs_p_vec).set_len(wtrs_p_len);
                        }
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
                if cref0 != blocker && self.value.v(cref[0]) == Lbool::TRUE {
                    unsafe {
                        (*wtrs_p_dat.add(w)).blocker = cref0;
                    }
                    w += 1;
                    continue;
                }
                let cref_len = cref.len();
                for i in 2..cref_len {
                    let lit = cref[i];
                    if !self.value.v(lit).is_false() {
                        cref.swap(1, i);
                        wtrs_p_len -= 1;
                        unsafe {
                            *wtrs_p_dat.add(w) = *wtrs_p_dat.add(wtrs_p_len);
                        }
                        self.watchers.wtrs[!cref[1]].push(Watcher::new(cid, cref0));
                        continue 'next_cls;
                    }
                }
                unsafe {
                    (*wtrs_p_dat.add(w)).blocker = cref0;
                }
                if self.value.v(cref0).is_false() {
                    unsafe {
                        (*wtrs_p_vec).set_len(wtrs_p_len);
                    }
                    return cid;
                }
                self.assign(cref0, cid);
                w += 1;
            }
            unsafe {
                (*wtrs_p_vec).set_len(wtrs_p_len);
            }
        }
        CREF_NONE
    }

    #[inline]
    fn propagate_domain(&mut self) -> CRef {
        while self.propagated < self.trail.len() as u32 {
            let p = self.trail[self.propagated];
            self.propagated += 1;
            let mut w = 0;
            let wtrs_p_vec = &mut self.watchers.wtrs[p] as *mut Gvec<Watcher>;
            let wtrs_p_dat = unsafe { (*wtrs_p_vec).as_mut_ptr() };
            let mut wtrs_p_len = unsafe { (*wtrs_p_vec).len() };
            'next_cls: while w < wtrs_p_len {
                let blocker = unsafe { (*wtrs_p_dat.add(w)).blocker };
                let v = self.value.v(blocker);
                if v == Lbool::TRUE || !self.domain.has(blocker.var()) {
                    w += 1;
                    continue;
                }
                let cid = unsafe { (*wtrs_p_dat.add(w)).clause };
                // For an original binary clause, the blocker is always
                // the only other literal. Avoid fetching the clause body
                // and orient the reason lazily during conflict analysis.
                if cid.binary() {
                    if v.is_false() {
                        self.orient_conflict(cid, p);
                        unsafe {
                            (*wtrs_p_vec).set_len(wtrs_p_len);
                        }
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
                    let v = self.value.v(cref0);
                    if v == Lbool::TRUE || !self.domain.has(cref0.var()) {
                        unsafe {
                            (*wtrs_p_dat.add(w)).blocker = cref0;
                        }
                        w += 1;
                        continue;
                    }
                }
                let cref_len = cref.len();
                for i in 2..cref_len {
                    let lit = cref[i];
                    if !self.value.v(lit).is_false() {
                        cref.swap(1, i);
                        wtrs_p_len -= 1;
                        unsafe {
                            *wtrs_p_dat.add(w) = *wtrs_p_dat.add(wtrs_p_len);
                        }
                        self.watchers.wtrs[!cref[1]].push(Watcher::new(cid, cref0));
                        continue 'next_cls;
                    }
                }
                unsafe {
                    (*wtrs_p_dat.add(w)).blocker = cref0;
                }
                if self.value.v(cref0).is_false() {
                    unsafe {
                        (*wtrs_p_vec).set_len(wtrs_p_len);
                    }
                    return cid;
                }
                self.assign(cref0, cid);
                w += 1;
            }
            unsafe {
                (*wtrs_p_vec).set_len(wtrs_p_len);
            }
        }
        CREF_NONE
    }

    #[inline]
    pub(super) fn propagate(&mut self) -> CRef {
        if self.highest_level() == 0 {
            self.propagate_full()
        } else {
            self.propagate_domain()
        }
    }

    pub(super) fn flip_to_none_inner(&mut self, var: Var) -> bool {
        if self.level[var] == 0 {
            return false;
        }
        let l = var.lit();
        let l = match self.value.v(l) {
            Lbool::TRUE => l,
            Lbool::FALSE => !l,
            _ => return true,
        };
        self.value.set_none(var);
        let mut w = 0;
        'next_cls: while w < self.watchers.wtrs[!l].len() {
            let watchers = &mut self.watchers.wtrs[!l];
            let cid = watchers[w].clause;
            let mut cref = self.cdb.get(cid);
            if cref[0] == l {
                cref.swap(0, 1);
            }
            debug_assert!(cref[1] == l);
            let new_watcher = Watcher::new(cid, cref[0]);
            let v = self.value.v(cref[0]);
            if v == Lbool::TRUE || (v != Lbool::FALSE && !self.domain.has(cref[0].var())) {
                watchers[w].blocker = cref[0];
                w += 1;
                continue;
            }
            for i in 2..cref.len() {
                let lit = cref[i];
                let v = self.value.v(lit);
                if v.is_true() || (v.is_none() && !self.domain.has(lit.var())) {
                    cref.swap(1, i);
                    watchers.swap_remove(w);
                    self.watchers.wtrs[!cref[1]].push(new_watcher);
                    continue 'next_cls;
                }
            }
            self.value.set(l);
            return false;
        }
        true
    }
}

#[cfg(test)]
mod tests {
    use crate::gipsat::DagCnfSolver;
    use logicrs::{DagCnf, Lit, LitVec, satif::Satif};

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
