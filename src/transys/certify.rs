use crate::{
    gipsat::DagCnfSolver,
    transys::{Transys, TransysIf, unroll::TransysUnroll},
};
use derive_more::{Deref, DerefMut};
use giputils::hash::GHashMap;
use logicrs::{Lit, LitVec, LitVvec, Var, VarVMap, satif::Satif};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct BlCex {
    pub input: Vec<LitVec>,
    pub state: Vec<LitVec>,
    pub prop: usize,
}

impl BlCex {
    #[inline]
    pub fn new() -> Self {
        Self::default()
    }

    #[allow(clippy::len_without_is_empty)]
    #[inline]
    pub fn len(&self) -> usize {
        self.input.len()
    }

    pub fn map_var(&self, f: impl Fn(Var) -> Var) -> Self {
        let input = self.input.iter().map(|w| w.map_var(&f)).collect();
        let state = self.state.iter().map(|w| w.map_var(&f)).collect();
        Self {
            input,
            state,
            prop: self.prop,
        }
    }

    pub fn filter_map_var(&self, f: impl Fn(Var) -> Option<Var>) -> Self {
        let input = self.input.iter().map(|w| w.filter_map_var(&f)).collect();
        let state = self.state.iter().map(|w| w.filter_map_var(&f)).collect();
        Self {
            input,
            state,
            prop: self.prop,
        }
    }

    pub fn map(&self, f: impl Fn(Lit) -> Lit) -> Self {
        let input = self.input.iter().map(|w| w.map(&f)).collect();
        let state = self.state.iter().map(|w| w.map(&f)).collect();
        Self {
            input,
            state,
            prop: self.prop,
        }
    }

    pub fn filter(&self, f: impl Fn(Lit) -> bool) -> Self {
        let input = self.input.iter().map(|w| w.filter(&f)).collect();
        let state = self.state.iter().map(|w| w.filter(&f)).collect();
        Self {
            input,
            state,
            prop: self.prop,
        }
    }

    pub fn filter_map(&self, f: impl Fn(Lit) -> Option<Lit>) -> Self {
        let input = self.input.iter().map(|w| w.filter_map(&f)).collect();
        let state = self.state.iter().map(|w| w.filter_map(&f)).collect();
        Self {
            input,
            state,
            prop: self.prop,
        }
    }

    pub fn concat(iter: impl IntoIterator<Item = BlCex>) -> Self {
        let mut res = Self::new();
        for cex in iter {
            res.input.extend(cex.input);
            res.state.extend(cex.state);
        }
        res
    }

    pub fn exact_init_state(&mut self, ts: &impl TransysIf) {
        let assump: Vec<_> = self.state[0]
            .iter()
            .chain(self.input[0].iter())
            .copied()
            .collect();
        let mut solver = cadical::CaDiCaL::new();
        ts.load_init(&mut solver);
        ts.load_trans(&mut solver, true);
        assert!(solver.solve(&assump));
        let mut state = LitVec::new();
        for l in ts.latch() {
            state.push(solver.sat_value_lit(l).unwrap());
        }
        let mut input = LitVec::new();
        for i in ts.input() {
            input.push(solver.sat_value_lit(i).unwrap());
        }
        (self.input[0], self.state[0]) = (input, state);
    }

    // All input and register values are supplied by the trace. Evaluate
    // 64 time points in parallel, then check *every* original clause and
    // every link between states. Failure remains inconclusive, e.g. for
    // non-functional CNF where the proposed gate values may be wrong.
    pub(crate) fn replay_complete(&self, ts: &Transys, init: bool) -> Option<usize> {
        if self.input.is_empty() || self.input.len() != self.state.len() {
            return None;
        }
        let mut values = vec![0u64; ts.rel.num_var()];
        let read = |values: &[u64], l: Lit| {
            let x = values[usize::from(l.var())];
            if l.polarity() { x } else { !x }
        };
        let mut last = 0;
        for start in (0..self.len()).step_by(64) {
            let end = (start + 64).min(self.len());
            let mask = u64::MAX >> (64 - (end - start));
            last = 1u64 << (end - start - 1);
            values.fill(0);
            for k in start..end {
                let (state, input) = (&self.state[k], &self.input[k]);
                if !state.iter().map(|l| l.var()).eq(ts.latch())
                    || !input.iter().map(|l| l.var()).eq(ts.input())
                {
                    return None;
                }
                for &l in state.iter().chain(input.iter()) {
                    values[usize::from(l.var())] |= u64::from(l.polarity()) << (k - start);
                }
            }
            for (v, clauses) in ts.rel.iter().skip(1) {
                if clauses.is_empty() {
                    continue;
                }
                let mut out = 0;
                for c in clauses {
                    if let Some((&z, args)) = c.as_slice().split_last()
                        && z.polarity()
                    {
                        out |= !args.iter().fold(0, |x, &l| x | read(&values, l));
                    }
                }
                values[usize::from(v)] = out;
            }
            let bit = |l| read(&values, l);
            if start == 0
                && init
                && ts
                    .init
                    .iter()
                    .any(|(&v, &l)| (bit(v.lit()) ^ bit(l)) & 1 != 0)
            {
                return None;
            }
            if ts.constraint().any(|l| bit(l) & mask != mask)
                || ts
                    .trans()
                    .any(|c| c.iter().fold(0, |x, &l| x | bit(l)) & mask != mask)
            {
                return None;
            }
            for k in start..end {
                let lane = 1u64 << (k - start);
                if self.state[k]
                    .iter()
                    .chain(self.input[k].iter())
                    .any(|&l| bit(l) & lane == 0)
                {
                    return None;
                }
            }
            // The last state in a batch also drives the first state of
            // the next batch, even when that batch contains a single step.
            for v in ts.latch() {
                let l = v.lit();
                if ((bit(ts.next(l)) << 1) ^ bit(l)) & mask & !1 != 0 {
                    return None;
                }
            }
            if end < self.len()
                && (!self.state[end].iter().map(|l| l.var()).eq(ts.latch())
                    || self.state[end].iter().any(|&l| bit(ts.next(l)) & last == 0))
            {
                return None;
            }
        }
        ts.bad.iter().position(|&l| read(&values, l) & last != 0)
    }

    pub fn exact_state(&mut self, ts: &Transys, init: bool) {
        if let Some(prop) = self.replay_complete(ts, init) {
            self.prop = prop;
            return;
        }
        let mut uts = TransysUnroll::new(ts);
        uts.unroll_to(self.len() - 1);
        let mut solver = cadical::CaDiCaL::new();
        if init {
            ts.load_init(&mut solver);
        }
        for k in 0..=uts.num_unroll {
            uts.load_trans(&mut solver, k, true);
            for l in self.state[k]
                .iter()
                .chain(self.input[k].iter())
                .map(|x| uts.lit_next(*x, k))
            {
                solver.add_clause(&[l]);
            }
        }
        assert!(solver.solve(&[]));
        *self = uts.cex(&solver);
        self.prop = ts
            .bad
            .iter()
            .position(|&b| {
                solver
                    .sat_value(uts.lit_next(b, uts.num_unroll))
                    .is_some_and(|v| v)
            })
            .unwrap();
    }

    pub fn lift(&mut self, ts: &Transys, additional_target: Option<impl Fn(usize) -> LitVec>) {
        let mut slv = DagCnfSolver::new(&ts.rel);
        let mut last_target = LitVec::from(ts.bad[self.prop]);
        for k in (0..self.len()).rev() {
            let assump: LitVec = self.input[k]
                .iter()
                .chain(self.state[k].iter())
                .copied()
                .collect();
            let mut cls = ts.constraint.clone();
            if let Some(at) = additional_target.as_ref() {
                cls.extend(at(k));
            }
            cls.extend(last_target);
            cls = !cls;
            assert!(!slv.solve_with_constraint(&assump, vec![cls]));
            self.state[k].retain(|l| slv.unsat_has(*l));
            last_target = ts.lits_next(&self.state[k]);
        }
    }
}

#[derive(Clone, Debug, Default, Serialize, Deserialize, Deref, DerefMut)]
pub struct BlProof {
    #[deref]
    #[deref_mut]
    pub proof: Transys,
    pub prop: usize,
}

impl BlProof {
    pub fn new(p: Transys) -> Self {
        Self { proof: p, prop: 0 }
    }

    pub fn merge(&mut self, other: &Self, ts: &Transys) {
        self.proof
            .merge(&other.proof, |v| (v <= ts.max_var()).then_some(v));
    }
}

#[derive(Debug, Clone)]
pub struct Restore {
    pub(crate) bvmap: VarVMap,
    pub(crate) fvmap: VarVMap,
    eqmap: GHashMap<Var, LitVec>,
    init_var: Option<Var>,
}

impl Restore {
    pub fn new(ts: &Transys) -> Self {
        Self {
            bvmap: VarVMap::new_self_map(ts.max_var()),
            fvmap: VarVMap::new_self_map(ts.max_var()),
            eqmap: GHashMap::default(),
            init_var: None,
        }
    }

    pub fn forward(&self, l: Lit) -> Lit {
        self.fvmap.lit_map(l).unwrap()
    }

    pub fn restore(&self, l: Lit) -> Lit {
        self.bvmap.lit_map(l).unwrap()
    }

    pub fn try_forward(&self, l: Lit) -> Option<Lit> {
        self.fvmap.lit_map(l)
    }

    pub fn try_restore(&self, l: Lit) -> Option<Lit> {
        self.bvmap.lit_map(l)
    }

    pub fn restore_var(&self, v: Var) -> Var {
        self.bvmap[v]
    }

    #[inline]
    pub fn remove(&mut self, v: Var) {
        if let Some(rv) = self.bvmap.remove(&v) {
            self.fvmap.remove(&rv);
        }
        if let Some(iv) = self.init_var
            && iv == v
        {
            self.init_var = None;
        }
    }

    #[inline]
    pub fn add_restore(&mut self, v: Var, l: Var) {
        assert!(!self.bvmap.contains_key(&v));
        self.bvmap.insert(v, l);
        self.fvmap.insert(l, v);
    }

    #[inline]
    pub fn map_var(&mut self, map: &impl Fn(Var) -> Var) {
        self.init_var = self.init_var.map(&map);
        self.bvmap.map_key(map);
        self.fvmap.map_value(map);
    }

    #[inline]
    pub fn filter_map_var(&mut self, map: &impl Fn(Var) -> Option<Var>) {
        self.init_var = self.init_var.map(|l| map(l).unwrap());
        self.bvmap.filter_map_key(map);
        self.fvmap.filter_map_value(map);
    }

    #[inline]
    pub fn retain(&mut self, f: impl Fn(Var) -> bool) {
        self.bvmap.retain(|&k, _| f(k));
        self.fvmap.retain(|_, k| f(*k));
        if let Some(iv) = self.init_var {
            assert!(f(iv));
        }
    }

    #[inline]
    pub fn replace(&mut self, x: Var, y: Lit) {
        let xm = self.bvmap[x].lit().not_if(!y.polarity());
        let ym = self.bvmap[y.var()];
        self.eqmap.entry(ym).or_default().push(xm);
        if let Some(fv) = self.bvmap.remove(&x) {
            self.fvmap.remove(&fv);
        }
        if let Some(iv) = self.init_var
            && iv == x
        {
            assert!(y.polarity());
            self.init_var = Some(y.var());
        }
    }

    pub fn eq_invariant(&self) -> LitVvec {
        let mut res = LitVvec::new();
        for (v, eq) in self.eqmap.iter() {
            for &e in eq.iter() {
                res.push(LitVec::from([v.lit(), !e]));
                res.push(LitVec::from([!v.lit(), e]));
            }
        }
        res
    }

    pub fn init_var(&self) -> Option<Var> {
        self.init_var
    }

    pub fn get_init_var(&mut self, ts: &mut Transys) -> Var {
        if let Some(iv) = self.init_var {
            return iv;
        }
        let iv = ts.add_init_var();
        self.init_var = Some(iv);
        iv
    }

    pub fn restore_eq_state(&self, s: &LitVec) -> LitVec {
        let mut res = s.clone();
        for l in s.iter() {
            if let Some(eq) = self.eqmap.get(&l.var()) {
                for &el in eq.iter() {
                    res.push(el.not_if(!l.polarity()));
                }
            }
        }
        res.sort();
        res.dedup();
        res
    }

    pub fn restore_cex(&self, cex: &BlCex) -> BlCex {
        let iv = self.init_var();
        let mut cex = cex.filter_map(|l| (iv != Some(l.var())).then(|| self.restore(l)));
        for s in cex.state.iter_mut() {
            *s = self.restore_eq_state(s);
        }
        cex
    }

    pub fn restore_proof(&self, mut proof: BlProof, ts: &Transys) -> BlProof {
        let prop = proof.prop;
        let mut res = ts.clone();
        proof.constraint.clear();
        res.merge(&proof, |v| self.bvmap.get(&v).copied());
        let eqi = self.eq_invariant();
        for cube in eqi {
            res.bad.push(res.rel.new_and(cube));
        }
        BlProof { proof: res, prop }
    }

    pub fn forward_cex(&self, cex: &BlCex) -> BlCex {
        assert!(self.eqmap.is_empty());
        let mut res = cex.clone();
        for k in 0..res.len() {
            res.input[k] = res.input[k]
                .iter()
                .filter_map(|l| self.try_forward(*l))
                .collect();
            res.state[k] = res.state[k]
                .iter()
                .filter_map(|l| self.try_forward(*l))
                .collect();
        }
        res
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn replay_checks_partial_batches_boundaries_and_the_final_property() {
        let mut ts = Transys::new();
        let pulse = ts.new_var();
        ts.add_input(pulse);
        let enable = ts.new_var();
        ts.add_input(enable);
        let x = ts.new_var();
        ts.add_latch(x, Some(Lit::FALSE), !x.lit());
        ts.constraint.push(enable.lit());
        ts.bad.push(ts.rel.new_and([pulse.lit(), x.lit()]));
        ts.bad.push(ts.rel.new_and([pulse.lit(), !x.lit()]));
        let trace = |len: usize, invert_from: usize, disabled: usize| {
            let mut path = BlCex::new();
            for k in 0..len {
                path.state.push(LitVec::from(
                    x.lit().not_if((k % 2 == 0) ^ (k >= invert_from)),
                ));
                path.input.push(LitVec::from([
                    pulse.lit().not_if(k + 1 != len),
                    enable.lit().not_if(k == disabled),
                ]));
            }
            path
        };
        for n in [1, 2, 63, 64, 65, 127, 128, 129, 150] {
            let valid = trace(n, n, n);
            assert_eq!(valid.replay_complete(&ts, true), Some(n % 2));
            let inverted = trace(n, 0, n);
            assert_eq!(inverted.replay_complete(&ts, false), Some(1 - n % 2));
            assert_eq!(inverted.replay_complete(&ts, true), None);
            for k in [0, 1, 62, 63, 64, 65, 127, 128, n - 1] {
                if k < n {
                    assert_eq!(trace(n, k, n).replay_complete(&ts, true), None);
                    assert_eq!(trace(n, n, k).replay_complete(&ts, true), None);
                }
            }
        }
    }
}
