use super::DagCnfSolver;
use logicrs::{DagCnf, Lbool, Lit, Var, VarMap};

// A watch probes both the assignment and membership of the same variable.
// These are independent: a root assignment may survive many domain changes.
#[derive(Clone, Copy)]
struct Slot(u8);

// Bits 1 and 0 encode the assignment. Flipping bit 0 negates a literal.
// For a local watch, bit 2 also makes out-of-domain variables skippable.
// Thus 0/1 are unknown, 2 is false, and all larger codes skip the watch.
impl Slot {
    const OUTSIDE: u8 = 4;
    const FALSE: u8 = 2;
    #[inline]
    fn enter(&mut self) -> bool {
        let fresh = self.0 & Self::OUTSIDE != 0;
        self.0 &= !Self::OUTSIDE;
        fresh
    }

    #[inline]
    fn leave(&mut self) {
        self.0 |= Self::OUTSIDE;
    }
}

// Local watches can be skipped even for a false literal outside the
// domain. Replacement candidates must always use the actual assignment.
#[derive(Clone, Copy)]
pub(super) struct WatchValue(u8);

impl WatchValue {
    #[inline]
    pub(super) fn skip(self) -> bool {
        self.0 > Slot::FALSE
    }

    #[inline]
    pub(super) fn is_false(self) -> bool {
        self.0 == Slot::FALSE
    }
}

impl Default for Slot {
    fn default() -> Self {
        Self(Self::OUTSIDE)
    }
}

#[derive(Clone)]
pub struct Domain {
    slots: VarMap<Slot>,
    set: Vec<Var>,
    fixed: u32,
}

impl Domain {
    pub fn new() -> Self {
        let mut d = Self {
            slots: VarMap::new_with(Var::CONST),
            set: Vec::new(),
            fixed: 1,
        };
        d.set(Lit::TRUE);
        d.insert(Var::CONST);
        d
    }

    pub fn extend_to(&mut self, var: Var) {
        self.slots.extend_to(var);
    }

    #[inline]
    pub fn v(&self, lit: Lit) -> Lbool {
        match self.watch::<false>(lit).0 {
            Slot::FALSE => Lbool::FALSE,
            3 => Lbool::TRUE,
            _ => Lbool::NONE.not_if(!lit.polarity()),
        }
    }

    #[inline]
    pub(super) fn watch<const LOCAL: bool>(&self, lit: Lit) -> WatchValue {
        let code = self.slots[lit].0 ^ u8::from(!lit.polarity());
        WatchValue(if LOCAL { code } else { code & !Slot::OUTSIDE })
    }

    #[inline]
    pub fn set(&mut self, lit: Lit) {
        let slot = &mut self.slots[lit];
        slot.0 = (slot.0 & Slot::OUTSIDE) | Slot::FALSE | u8::from(lit.polarity());
    }

    #[inline]
    pub fn set_none(&mut self, var: Var) {
        self.slots[var].0 &= Slot::OUTSIDE;
    }

    #[inline]
    pub fn iter(&self) -> std::slice::Iter<'_, Var> {
        self.set.iter()
    }

    #[inline]
    pub fn insert(&mut self, var: Var) {
        if self.slots[var].enter() {
            self.set.push(var);
        }
    }

    #[inline]
    pub fn reset(&mut self) {
        while self.len() > self.fixed {
            let v = self.set.pop().unwrap();
            self.slots[v].leave();
        }
    }

    pub fn enable_local(&mut self, domain: impl Iterator<Item = Var>, dc: &DagCnf) {
        self.reset();
        for r in domain {
            self.insert(r);
        }
        // Only work[..end] is live. Reserve space for a whole fan-in list
        // so a duplicate can write the next slot without advancing the tail.
        // First visits stay in breadth-first order for the decision queue.
        let mut now = self.fixed as usize;
        let mut end = self.set.len();
        let seen = &mut self.slots;
        let work = &mut self.set;
        while now < end {
            let deps = dc.dep(work[now]);
            now += 1;
            if end + deps.len() > work.len() {
                work.resize((end + deps.len()).max(2 * end), Var::CONST);
            }
            for &v in deps {
                work[end] = v;
                end += usize::from(seen[v].enter());
            }
        }
        work.truncate(end);
    }

    #[inline]
    pub fn has(&self, var: Var) -> bool {
        self.slots[var].0 & Slot::OUTSIDE == 0
    }

    #[inline]
    pub fn len(&self) -> u32 {
        self.set.len() as u32
    }
}

impl DagCnfSolver {
    #[inline]
    pub fn add_domain(&mut self, var: Var, deps: bool) {
        assert_eq!(self.highest_level(), 0);
        if !self.domain.v(var.lit()).is_none() {
            return;
        }
        self.domain.reset();
        self.domain.insert(var);
        if deps {
            let mut queue = self.dc.dep(var).to_vec();
            while let Some(d) = queue.pop() {
                if self.domain.has(d) {
                    continue;
                }
                self.domain.insert(d);
                for dd in self.dc.dep(d).iter() {
                    queue.push(*dd);
                }
            }
        }
        self.domain.fixed = self.domain.len();
    }

    #[inline]
    pub fn domain_has(&self, var: Var) -> bool {
        self.domain.has(var)
    }

    pub fn set_domain(&mut self, domain: impl IntoIterator<Item = Lit>) {
        self.reset();
        self.temporary_domain = true;
        self.domain
            .enable_local(domain.into_iter().map(|l| l.var()), &self.dc);
        assert!(!self.domain.has(self.constrain_act));
        self.domain.insert(self.constrain_act);
        self.vsids.enable_bucket = true;
        self.vsids.bucket.clear();
        self.prune_fixed();
    }

    pub fn unset_domain(&mut self) {
        self.temporary_domain = false;
    }

    #[inline]
    fn prune_fixed(&mut self) {
        assert_eq!(self.highest_level(), 0);
        let mut now = 0;
        while now < self.domain.fixed {
            let d = self.domain.set[now as usize];
            if self.domain.v(d.lit()).is_none() {
                now += 1;
            } else {
                self.domain.fixed -= 1;
                let last = self.domain.fixed as usize;
                self.domain.set.swap(now as usize, last);
                self.domain.set.swap_remove(last);
                self.domain.slots[d].leave();
            }
        }
    }

    pub fn push_to_vsids(&mut self) {
        self.prune_fixed();
        self.enqueue_domain();
    }

    #[inline]
    fn enqueue_domain(&mut self) {
        for &v in self.domain.iter() {
            self.vsids.push(v);
        }
        self.prepared_vsids = true;
    }

    // A lift or a deletion trial often ends at a contradicted assumption.
    // The domain is needed for propagation, but its queue can wait until
    // the first decision or activity bump. Include assigned variables in
    // their original order so backtracking retains their bucket positions.
    #[inline]
    pub(super) fn prepare_temporary(&mut self) {
        if self.temporary_domain && !self.prepared_vsids {
            self.enqueue_domain();
        }
    }

    #[inline]
    pub fn prepare_vsids(&mut self) {
        if !self.prepared_vsids && !self.temporary_domain {
            self.prepared_vsids = true;
            for d in self.domain.iter() {
                if self.domain.v(d.lit()).is_none() {
                    self.vsids.push(*d);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use logicrs::{LitVec, satif::Satif};

    #[test]
    fn local_watches_skip_outside_variables_without_losing_assignments() {
        let x = Var::new(1);
        let mut d = Domain::new();
        d.extend_to(x);
        assert!(d.v(Lit::TRUE).is_true());
        for assignment in [None, Some(false), Some(true)] {
            if let Some(polarity) = assignment {
                d.set(Lit::new(x, polarity));
            }
            for inside in [false, true, false] {
                if inside {
                    d.insert(x);
                } else {
                    d.reset();
                }
                for lit in [x.lit(), !x.lit()] {
                    let value = assignment
                        .map(Lbool::from)
                        .unwrap_or_default()
                        .not_if(!lit.polarity());
                    assert_eq!(d.v(lit), value);
                    let global = d.watch::<false>(lit);
                    let local = d.watch::<true>(lit);
                    assert_eq!(global.skip(), value.is_true());
                    assert_eq!(global.is_false(), value.is_false());
                    assert_eq!(local.skip(), !inside || value.is_true());
                    assert_eq!(local.is_false(), inside && value.is_false());
                }
            }
            d.insert(x);
            d.set_none(x);
            assert!(d.has(x));
            assert!(d.v(x.lit()).is_none());
        }
    }

    #[test]
    fn contradicted_assumptions_need_no_temporary_queue() {
        let mut dc = DagCnf::new();
        let [a, b, c] = std::array::from_fn(|_| dc.new_var().lit());
        let mut s = DagCnfSolver::new(&dc);
        s.add_clause(&[!a, b]);
        s.set_domain([a, b, c]);
        for _ in 0..3 {
            assert!(!s.solve(&[a, !b]));
            assert!(s.unsat_has(a) && s.unsat_has(!b));
            assert!(!s.prepared_vsids);
        }
        assert!(s.solve(&[]));
        assert!(s.prepared_vsids);
        assert!(s.sat_value(c).is_some());
        assert!(s.solve(&[!a]));
        assert!(s.sat_value(c).is_some());
        s.unset_domain();
        s.set_domain([a, b]);
        assert!(!s.prepared_vsids);
        assert!(!s.domain_has(c.var()));
        assert!(!s.solve(&[a, !b]));
        s.unset_domain();
        assert!(s.solve(&[a]));
        assert_eq!(s.sat_value(b), Some(true));
    }

    #[test]
    fn temporary_domain_matches_eager_queue_across_conflicts_and_reuse() {
        let mut dc = DagCnf::new();
        let x: [Lit; 6] = std::array::from_fn(|_| dc.new_var().lit());
        let mut lazy = DagCnfSolver::new(&dc);
        // x[0] forces incompatible values of x[2] through x[1].
        lazy.add_clause(&[!x[0], x[1]]);
        lazy.add_clause(&[!x[1], x[2]]);
        lazy.add_clause(&[!x[0], !x[2]]);
        lazy.add_clause(&[x[3], x[4], !x[5]]);
        let mut eager = lazy.clone();
        for round in 0..300 {
            let mut roots = x;
            roots.rotate_left(round % x.len());
            lazy.set_domain(roots);
            eager.set_domain(roots);
            eager.push_to_vsids();
            for assumptions in [&[x[0]][..], &[], &roots[..2], &[!x[4], x[5]]] {
                let clause = vec![LitVec::from_iter([!roots[2], roots[4]])];
                let sat = lazy.solve_with_constraint(assumptions, clause.clone());
                assert_eq!(sat, eager.solve_with_constraint(assumptions, clause));
                if sat {
                    for v in x {
                        assert_eq!(lazy.sat_value(v), eager.sat_value(v));
                    }
                } else {
                    for &l in assumptions {
                        assert_eq!(lazy.unsat_has(l), eager.unsat_has(l));
                    }
                }
            }
            lazy.unset_domain();
            eager.unset_domain();
        }
    }

    #[test]
    fn local_domains_preserve_breadth_first_order_and_reset_membership() {
        let mut dc = DagCnf::new();
        let leaves: Vec<_> = (0..96).map(|_| dc.new_var()).collect();
        let gates: Vec<_> = leaves
            .windows(17)
            .map(|w| dc.new_and(w.iter().map(|v| v.lit())).var())
            .collect();
        let top = dc.new_or(gates.iter().map(|v| v.lit())).var();
        let mut domain = Domain::new();
        domain.extend_to(top);
        domain.insert(leaves[0]);
        domain.fixed = domain.len();
        let fixed = domain.set.clone();

        for roots in [
            vec![],
            vec![top, top, leaves[0]],
            vec![gates[1], gates[0], gates[1], leaves[7]],
            vec![leaves[95]],
            vec![top, gates[5], top, gates[2]],
            vec![],
        ] {
            // Reference traversal inserts only the first occurrence of each variable.
            let mut expected = fixed.clone();
            for &root in &roots {
                if !expected.contains(&root) {
                    expected.push(root);
                }
            }
            let mut cursor = fixed.len();
            while cursor < expected.len() {
                for &v in dc.dep(expected[cursor]) {
                    if !expected.contains(&v) {
                        expected.push(v);
                    }
                }
                cursor += 1;
            }
            domain.enable_local(roots.into_iter(), &dc);
            assert_eq!(domain.set, expected);
            for &v in leaves.iter().chain(&gates).chain([&top]) {
                assert_eq!(domain.has(v), expected.contains(&v));
            }
        }
    }
}
