use crate::{
    gipsat::DagCnfSolver,
    transys::{Transys, TransysIf, unroll::TransysUnroll},
};
use logicrs::{Lit, LitVec, Var, VarSet, satif::Satif};

pub struct TsLift {
    _ts: Box<Transys>,
    uts: TransysUnroll<Transys>,
    slv: DagCnfSolver,
    targets: VarSet,
}

impl TsLift {
    pub fn new(uts: TransysUnroll<Transys>) -> Self {
        let ts = Box::new(uts.compile());
        let slv = DagCnfSolver::new(&ts.rel);
        let targets = VarSet::new_with(ts.max_var());
        Self {
            _ts: ts,
            uts,
            slv,
            targets,
        }
    }

    pub(crate) fn keep_binary_order(&mut self) {
        self.slv.keep_binary_order = true;
    }

    pub fn lift(
        &mut self,
        satif: &mut impl Satif,
        target: impl IntoIterator<Item = impl AsRef<Lit>>,
        order: impl FnMut(usize, &mut [Lit]) -> bool,
    ) -> (LitVec, Vec<LitVec>) {
        self.complex_lift(satif, self.uts.latch.clone(), target, order)
    }

    pub fn complex_lift(
        &mut self,
        satif: &mut impl Satif,
        state: impl IntoIterator<Item = impl AsRef<Var>>,
        target: impl IntoIterator<Item = impl AsRef<Lit>>,
        mut order: impl FnMut(usize, &mut [Lit]) -> bool,
    ) -> (LitVec, Vec<LitVec>) {
        self.targets.clear();
        let cls: LitVec = target
            .into_iter()
            .map(|l| {
                let lit = *l.as_ref();
                self.targets.insert(lit.var());
                !lit
            })
            .collect();
        if cls.is_empty() {
            return (LitVec::new(), vec![]);
        }
        let mut inputs = Vec::new();
        let mut inputs_flatten = LitVec::new();
        for k in 0..=self.uts.num_unroll {
            let mut input = LitVec::new();
            for i in self.uts.input() {
                let lit = self.uts.lit_next(i.lit(), k);
                if let Some(v) = satif.sat_value(lit) {
                    input.push(i.lit().not_if(!v));
                    inputs_flatten.push(lit.not_if(!v));
                }
            }
            inputs.push(input);
        }
        self.slv.set_domain(cls.iter().cloned());
        let mut states = LitVec::new();
        for s in state.into_iter() {
            let s = *s.as_ref();
            let lit = s.lit();
            if self.slv.domain_has(lit.var())
                && let Some(v) = satif.sat_value(lit)
                && (self.targets.has(s) || !satif.flip_to_none(s))
            {
                states.push(lit.not_if(!v));
            }
        }
        for i in 0.. {
            if states.is_empty() {
                break;
            }
            if !order(i, &mut states) {
                break;
            }
            let olen = states.len();
            states = self
                .slv
                .minimal_premise(&inputs_flatten, &states, &cls)
                .unwrap();
            if states.len() == olen {
                break;
            }
        }
        self.slv.unset_domain();
        (states, inputs)
    }
}
