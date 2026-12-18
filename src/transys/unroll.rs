use super::{Transys, TransysIf};
use crate::transys::certify::BlCex;
use giputils::{hash::GHashMap, ptr::Gptr};
use logicrs::{Lit, LitVec, LitVvec, Var, VarMap, VarRange, satif::Satif};
use std::ops::Deref;

#[derive(Debug, Clone)]
pub struct TransysUnroll<T: TransysIf> {
    pub ts: Gptr<T>,
    pub num_unroll: usize,
    pub max_var: Var,
    // Frame zero is the identity. Each later frame stores only the
    // positive literal, including its sign after latch substitution.
    frames: Vec<VarMap<Lit>>,
    simple_path: Option<Vec<Vec<LitVec>>>,
    pub opt: GHashMap<Var, Var>,
    pub connect: Option<Vec<LitVvec>>,
    pub optcst: Option<Vec<LitVvec>>,
}

impl<T: TransysIf> Deref for TransysUnroll<T> {
    type Target = T;

    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.ts
    }
}

impl<T: TransysIf> TransysUnroll<T> {
    pub fn new(ts: &T) -> Self {
        Self {
            ts: Gptr::new(ts),
            num_unroll: 0,
            max_var: ts.max_var(),
            frames: Vec::new(),
            simple_path: None,
            opt: GHashMap::new(),
            connect: None,
            optcst: None,
        }
    }

    pub fn enable_simple_path(&mut self)
    where
        T: Clone,
    {
        assert!(self.num_unroll == 0);
        self.simple_path = Some(Vec::new());
    }

    pub fn enable_optional_connect(&mut self)
    where
        T: Clone,
    {
        assert!(self.num_unroll == 0);
        for v in self.ts.latch() {
            let n = self.ts.next(v.lit());
            if !self.opt.contains_key(&n.var()) {
                self.max_var += 1;
                let c = self.max_var;
                self.opt.insert(n.var(), c);
            }
        }
        self.connect = Some(vec![LitVvec::new()]);
    }

    pub fn enable_optional_constraint(&mut self)
    where
        T: Clone,
    {
        assert!(self.num_unroll == 0);
        let mut rel = LitVvec::new();
        for c in self.ts.constraint() {
            let cc = self.opt.get(&c.var()).copied().unwrap_or_else(|| {
                self.max_var += 1;
                self.opt.insert(c.var(), self.max_var);
                self.max_var
            });
            rel.push(LitVec::from([!cc.lit(), c]));
        }
        self.optcst = Some(vec![rel]);
    }

    #[inline]
    pub fn new_var(&mut self) -> Var {
        self.max_var += 1;
        self.max_var
    }

    #[inline]
    pub fn var_next(&self, var: Var, num: usize) -> Var {
        self.lit_next(var.lit(), num).var()
    }

    #[inline]
    pub fn lit_next(&self, lit: Lit, num: usize) -> Lit {
        if num == 0 {
            lit
        } else {
            self.frames[num - 1][lit.var()].not_if(!lit.polarity())
        }
    }

    #[inline]
    #[allow(unused)]
    pub fn lits_next(
        &self,
        lits: impl IntoIterator<Item = impl AsRef<Lit>>,
        num: usize,
    ) -> impl Iterator<Item = Lit> {
        lits.into_iter()
            .map(move |l| self.lit_next(*l.as_ref(), num))
    }

    fn single_simple_path(&mut self, i: usize, j: usize) {
        let mut ors = LitVec::new();
        for l in self.ts.latch() {
            let l = l.lit();
            let li = self.lit_next(l, i);
            let lj = self.lit_next(l, j);
            self.max_var += 1;
            let n = self.max_var.lit();
            let rel = LitVvec::cnf_xor(n, li, lj);
            self.simple_path.as_mut().unwrap()[self.num_unroll - 1].extend(rel);
            ors.push(n);
        }
        self.simple_path.as_mut().unwrap()[self.num_unroll - 1].push(ors);
    }

    fn simple_path(&mut self) {
        let simple_path = self.simple_path.as_mut().unwrap();
        assert!(simple_path.len() == self.num_unroll - 1);
        simple_path.push(Vec::new());
        for i in 0..self.num_unroll {
            self.single_simple_path(i, self.num_unroll);
        }
    }

    pub fn unroll(&mut self) {
        let mut frame = VarMap::new_with(self.ts.max_var());
        frame[Var::CONST] = Var::CONST.lit();
        if self.connect.is_none() {
            for v in self.ts.latch() {
                frame[v] = self.lit_next(self.ts.next(v.lit()), self.num_unroll);
            }
        }
        // Allocate unlinked variables in the original order so that SAT
        // decisions stay stable, even when the latches are interleaved.
        for v in VarRange::new_inclusive(Var::CONST, self.ts.max_var()) {
            if frame[v].is_none() {
                self.max_var += 1;
                frame[v] = self.max_var.lit();
            }
        }
        if self.connect.is_some() {
            let mut cr = LitVvec::new();
            for l in self.ts.latch() {
                let l = l.lit();
                let n = self.ts.next(l);
                let c = self.opt[&n.var()];
                let n1 = self.lit_next(n, self.num_unroll);
                let n2 = frame[l.var()];
                cr.push(LitVec::from([!c.lit(), n1, !n2]));
                cr.push(LitVec::from([!c.lit(), !n1, n2]));
            }
            self.connect.as_mut().unwrap().push(cr);
        }
        if let Some(crel) = self.optcst.as_mut() {
            let mut cr = LitVvec::new();
            for c in self.ts.constraint() {
                let cc = self.opt[&c.var()];
                let cn = frame[c.var()].not_if(!c.polarity());
                cr.push(LitVec::from([!cc.lit(), cn]));
            }
            crel.push(cr);
        }
        self.frames.push(frame);
        self.num_unroll += 1;
        if self.simple_path.is_some() {
            self.simple_path();
        }
    }

    pub fn unroll_to(&mut self, k: usize) {
        while self.num_unroll < k {
            self.unroll()
        }
    }

    pub fn load_trans<S: Satif + ?Sized>(&self, satif: &mut S, u: usize, constraint: bool) {
        satif.new_var_to(self.max_var);
        if u == 0 {
            for clause in self.ts.trans() {
                satif.add_clause(clause);
            }
        } else {
            let mut mapped = Vec::new();
            for clause in self.ts.trans() {
                mapped.clear();
                mapped.extend(self.lits_next(clause.iter(), u));
                satif.add_clause(&mapped);
            }
        }
        if constraint {
            for c in self.ts.constraint() {
                let c = self.lit_next(c, u);
                satif.add_clause(&[c]);
            }
        }
        if let Some(simple_path) = self.simple_path.as_ref()
            && u > 0
        {
            for c in simple_path[u - 1].iter() {
                satif.add_clause(c);
            }
        }
        if let Some(crel) = self.connect.as_ref() {
            for cls in crel[u].iter() {
                satif.add_clause(cls);
            }
        }
        if let Some(crel) = self.optcst.as_ref() {
            for cls in crel[u].iter() {
                satif.add_clause(cls);
            }
        }
    }

    pub fn cex<S: Satif + ?Sized>(&self, satif: &S) -> BlCex {
        let mut cex = BlCex::default();
        for k in 0..=self.num_unroll {
            let mut w = LitVec::new();
            for l in self.ts.input() {
                let l = l.lit();
                let kl = self.lit_next(l, k);
                if let Some(v) = satif.sat_value(kl) {
                    w.push(l.not_if(!v));
                }
            }
            cex.input.push(w);
            let mut w = LitVec::new();
            for l in self.ts.latch() {
                let l = l.lit();
                let kl = self.lit_next(l, k);
                if let Some(v) = satif.sat_value(kl) {
                    w.push(l.not_if(!v));
                }
            }
            cex.state.push(w);
        }
        cex
    }
}
impl TransysUnroll<Transys> {
    pub fn compile(&self) -> Transys {
        if self.num_unroll == 0 {
            return self.ts.deref().clone();
        }
        let mut input = Vec::new();
        let mut constraint = LitVec::new();
        let mut rel = self.ts.rel.clone();
        for u in 0..=self.num_unroll {
            for i in self.ts.input.iter() {
                input.push(self.lit_next(i.lit(), u).var());
            }
            for c in self.ts.constraint.iter() {
                let c = self.lit_next(*c, u);
                constraint.push(c);
            }
            // The clone already contains all definitions for frame zero.
            if u == 0 {
                continue;
            }
            for (v, cls) in self.ts.rel.iter() {
                let v = self.var_next(v, u);
                if v <= rel.max_var() && rel.has_rel(v) {
                    continue;
                }
                rel.add_rel_owned(
                    v,
                    cls.iter().cloned().map(|mut clause| {
                        for l in clause.iter_mut() {
                            *l = self.lit_next(*l, u);
                        }
                        clause
                    }),
                );
            }
        }
        let next = self
            .ts
            .next
            .iter()
            .map(|(v, n)| (*v, self.lit_next(*n, self.num_unroll)))
            .collect();
        assert!(self.ts.justice.is_empty());
        let bad = self.lits_next(&self.ts.bad, self.num_unroll).collect();
        Transys {
            input,
            latch: self.ts.latch.clone(),
            next,
            init: self.ts.init.clone(),
            bad,
            constraint,
            justice: Default::default(),
            rel,
        }
    }

    pub fn internal_signals(&self) -> Transys {
        assert!(self.num_unroll == 1);
        let keep = self.ts.rel.fanouts(self.ts.input());
        let mut rel = self.ts.rel.clone();
        for (v, cls) in self.ts.rel.iter() {
            if keep.contains(&v) {
                continue;
            }
            let v = self.var_next(v, 1);
            if v <= rel.max_var() && rel.has_rel(v) {
                continue;
            }
            let cls: Vec<LitVec> = cls.iter().map(|c| self.lits_next(c, 1).collect()).collect();
            rel.add_rel(v, &cls);
        }
        let mut latch = Vec::new();
        let mut next = GHashMap::new();
        for v in VarRange::new_inclusive(Var::new(1), self.ts.max_var()) {
            if !keep.contains(&v) {
                latch.push(v);
                next.insert(v, self.lit_next(v.lit(), 1));
            }
        }

        // TODO: EXTEND INIT

        assert!(self.ts.justice.is_empty());
        Transys {
            input: self.ts.input.clone(),
            latch,
            next,
            init: self.ts.init.clone(),
            bad: self.ts.bad.clone(),
            constraint: self.ts.constraint.clone(),
            justice: Default::default(),
            rel,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn frames_substitute_signed_chains_and_constants() {
        let mut ts = Transys::new();
        let x = ts.new_var();
        let i = ts.new_var();
        let y = ts.new_var();
        let z = ts.new_var();
        ts.add_input(i);
        ts.add_latch(x, None, !i.lit());
        ts.add_latch(y, None, !x.lit());
        ts.add_latch(z, None, Lit::TRUE);
        let mut u = TransysUnroll::new(&ts);
        assert!(u.frames.is_empty());
        u.unroll_to(5);
        for k in 0..=5 {
            assert_eq!(u.lit_next(Lit::TRUE, k), Lit::TRUE);
            assert_eq!(u.lit_next(Lit::FALSE, k), Lit::FALSE);
            assert_eq!(u.lit_next(!y.lit(), k), !u.lit_next(y.lit(), k));
            if k > 0 {
                assert_eq!(u.lit_next(x.lit(), k), !u.lit_next(i.lit(), k - 1));
                assert_eq!(u.lit_next(z.lit(), k), Lit::TRUE);
                assert_ne!(u.var_next(i, k), u.var_next(i, k - 1));
            }
            if k >= 2 {
                assert_eq!(u.lit_next(y.lit(), k), u.lit_next(i.lit(), k - 2));
            }
        }
    }

    #[test]
    fn compilation_preserves_signed_drivers_and_each_frames_constraints() {
        let mut ts = Transys::new();
        let i = ts.new_var();
        let x = ts.new_var();
        let y = ts.new_var();
        ts.add_input(i);
        let g = ts.rel.new_and([!x.lit(), i.lit()]);
        ts.add_latch(x, Some(Lit::FALSE), !g);
        ts.add_latch(y, None, !x.lit());
        ts.constraint.push(!g);
        ts.bad.push(y.lit());
        let mut u = TransysUnroll::new(&ts);
        for k in 0..=3 {
            u.unroll_to(k);
            let model = u.compile();
            assert_eq!(model.init, ts.init);
            assert_eq!(model.next(x.lit()), u.lit_next(!g, k));
            assert_eq!(model.next(y.lit()), u.lit_next(!x.lit(), k));
            assert_eq!(model.bad[0], u.lit_next(y.lit(), k));
            assert_eq!(model.input.len(), k + 1);
            assert_eq!(model.constraint.len(), k + 1);
            for j in 0..=k {
                assert_eq!(model.input[j], u.var_next(i, j));
                assert_eq!(model.constraint[j], u.lit_next(!g, j));
                let clauses = &model.rel[u.var_next(g.var(), j)];
                assert_eq!(clauses.len(), ts.rel[g.var()].len());
                for (actual, original) in clauses.iter().zip(&ts.rel[g.var()]) {
                    let mut expected: Vec<_> = u.lits_next(original.iter(), j).collect();
                    expected.sort();
                    assert_eq!(actual.as_slice(), expected);
                }
            }
        }
    }

    #[test]
    fn optional_connections_keep_latches_fresh_and_constraints_signed() {
        let mut ts = Transys::new();
        let i = ts.new_var();
        let x = ts.new_var();
        ts.add_input(i);
        ts.add_latch(x, None, !i.lit());
        ts.constraint.push(!x.lit());
        let mut u = TransysUnroll::new(&ts);
        u.enable_optional_connect();
        u.enable_optional_constraint();
        u.unroll_to(3);
        for k in 1..=3 {
            let prev = u.lit_next(i.lit(), k - 1);
            let next = u.lit_next(x.lit(), k);
            assert_ne!(prev.var(), next.var());
            let link = u.opt[&i].lit();
            let cond = u.opt[&x].lit();
            let clauses = &u.connect.as_ref().unwrap()[k];
            assert_eq!(clauses[0].as_slice(), &[!link, !prev, !next]);
            assert_eq!(clauses[1].as_slice(), &[!link, prev, next]);
            let conditions = &u.optcst.as_ref().unwrap()[k];
            assert_eq!(conditions[0].as_slice(), &[!cond, !next]);
        }
    }
}
