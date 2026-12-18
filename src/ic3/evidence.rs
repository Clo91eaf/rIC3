//! Only successful searches produce evidence. Keep a single source for the
//! verdict and its certificate, constructing large witnesses only on demand.
use super::{IC3, affine, interleave};
use crate::{
    BlCex, BlProof, McBlCertificate, McCertificate, McResult, MpMcResult, transys::Transys,
};
use logicrs::{Lit, LitVec, LitVvec};

pub(super) enum Evidence {
    Trace(BlCex),
    // The satisfying assignment stays in the incremental bounded solver.
    Bounded(usize),
    Sequence(affine::Path),
    Proof(Box<BlProof>),
    Reachable(Vec<Vec<Lit>>),
    Interleaved(interleave::Closure),
    Induction {
        depth: usize,
        cubes: LitVvec,
        // Original circuit with definitions for projected state predicates.
        extended: Option<Box<Transys>>,
    },
}

impl Evidence {
    pub(super) fn proof(proof: BlProof) -> Self {
        Self::Proof(Box::new(proof))
    }

    pub(super) fn induction(depth: usize) -> Self {
        Self::Induction {
            depth,
            cubes: LitVvec::new(),
            extended: None,
        }
    }

    pub(super) fn result(&self) -> McResult {
        match self {
            Self::Bounded(depth) => McResult::SAT(*depth),
            Self::Trace(trace) => McResult::SAT(trace.len() - 1),
            Self::Sequence(path) => McResult::SAT(path.depth()),
            Self::Proof(_) | Self::Reachable(_) | Self::Interleaved(_) | Self::Induction { .. } => {
                McResult::UNSAT
            }
        }
    }
}

impl IC3 {
    pub(super) fn accept(&mut self, evidence: Evidence) -> McResult {
        let result = evidence.result();
        self.evidence = Some(evidence);
        result
    }

    pub(super) fn finish_search(&mut self, evidence: Evidence) -> MpMcResult {
        let result = self.accept(evidence);
        self.finish_with_result(result)
    }

    pub(super) fn finish_with_result(&mut self, result: McResult) -> MpMcResult {
        self.set_result(0, result);
        if let Some(Evidence::Sequence(path)) = &self.evidence {
            self.base.tracer.trace_sequence(path);
        } else if self.tracer.need_cert() && !result.is_unknown() {
            let cert = match result {
                McResult::UNSAT => McBlCertificate::UNSAT(self.proof()),
                McResult::SAT(_) => McBlCertificate::SAT(self.cex()),
                McResult::Unknown(_) => unreachable!(),
            };
            self.tracer.trace_cert(&McCertificate::Bl(cert));
        }
        self.finish_progress(result);
        self.finish_checking()
    }

    pub fn proof(&mut self) -> BlProof {
        match &self.evidence {
            Some(Evidence::Proof(proof)) => return (**proof).clone(),
            Some(Evidence::Reachable(states)) => return self.reachable_proof(states),
            Some(Evidence::Interleaved(closure)) => return closure.proof(&self.ots),
            Some(Evidence::Induction {
                depth,
                cubes,
                extended,
            }) => {
                let ts = extended.as_deref().unwrap_or(&self.ots);
                return crate::kind::Kind::induction_proof(ts.clone(), *depth, cubes.clone(), 0);
            }
            Some(Evidence::Trace(_) | Evidence::Sequence(_) | Evidence::Bounded(_)) => {
                panic!("counterexample has no proof")
            }
            None => (),
        }
        let mut proof = self.ots.clone();
        if let Some(iv) = self.rst.init_var() {
            let piv = proof.add_init_var();
            self.rst.add_restore(iv, piv);
        }
        let mut invariants = self.inner_invariant();
        for c in self.ts.constraint.clone() {
            proof
                .rel
                .migrate(&self.ts.rel, c.var(), &mut self.rst.bvmap);
            invariants.push(LitVec::from(!c));
        }
        let mut invariants: LitVvec = invariants
            .iter()
            .map(|l| LitVec::from_iter(l.iter().map(|l| self.rst.restore(*l))))
            .collect();
        invariants.extend(self.rst.eq_invariant());
        let certifaiger_dnf: Vec<_> = invariants
            .into_iter()
            .map(|c| proof.rel.new_and(c))
            .collect();
        let invariants = proof.rel.new_or(certifaiger_dnf);
        let bad = proof.rel.new_or(proof.bad);
        proof.bad = LitVec::from(proof.rel.new_or([invariants, bad]));
        BlProof {
            proof,
            prop: self.cfg.prop.unwrap_or(0),
        }
    }

    pub fn cex(&mut self) -> BlCex {
        if let Some(Evidence::Trace(trace)) = &self.evidence {
            return trace.clone();
        }
        let mut res = if matches!(self.evidence, Some(Evidence::Bounded(_))) {
            self.localabs.cex()
        } else {
            let mut res = BlCex::default();
            let b = self.obligations.peak().unwrap();
            assert!(b.frame == 0);
            let mut b = Some(b);
            while let Some(bad) = b {
                res.state.push(bad.state.as_litvec().clone());
                res.input.push(bad.input[0].clone());
                for i in &bad.input[1..] {
                    res.input.push(i.clone());
                    res.state.push(LitVec::new());
                }
                b = bad.next.clone();
            }
            res
        };
        let iv = self.rst.init_var();
        res = res.filter_map(|l| {
            (iv != Some(l.var()))
                .then(|| self.rst.try_restore(l))
                .flatten()
        });
        for s in res.state.iter_mut() {
            *s = self.rst.restore_eq_state(s);
        }
        res.exact_state(&self.ots, true);
        res
    }
}
