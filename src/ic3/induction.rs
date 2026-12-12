use super::IC3;
use crate::{
    McResult,
    transys::{TransysIf, unroll::TransysUnroll},
};
use logicrs::{Lit, LitVec, satif::Satif};

impl IC3 {
    // Pipelines can reach a long safe prefix with few lemmas, then spend
    // most of the search rediscovering long-range data dependencies.
    // Reuse that prefix as the base for a bounded k-induction attempt.
    pub(super) fn try_induction(&mut self, depth: usize) -> Option<McResult> {
        let ts = &self.ots;
        if !self.cfg.adaptive
            || self.completed_depth != Some(depth)
            || ts.constraint.is_empty()
            || ts.constraint.len() * 16 >= ts.latch.len()
            || self.is_interrupted()
        {
            return None;
        }
        let size = ts.rel.num_var();
        if depth == 0 && ts.latch.len() >= 128 && size > 128 * ts.latch.len() && size <= 500_000 / 5
        {
            // Large combinational cones make each lifting step expensive.
            // Check a short window before generating the first obligations.
            self.induct_from_prefix(depth, 4, 4, 3500)
        } else if depth == 16
            && ts.input.len() * 4 < ts.latch.len()
            && size <= 500_000 / (2 * depth + 1)
        {
            self.induct_from_prefix(depth, 2 * depth, depth + 2, 65_000)
        } else {
            None
        }
    }

    fn induct_from_prefix(
        &mut self,
        depth: usize,
        end: usize,
        first_step: usize,
        budget: i32,
    ) -> Option<McResult> {
        // No abstractions or input sampling are allowed in this solver.
        // Only unit initial conditions can be supplied as assumptions.
        let ts = &self.ots;
        let mut init = LitVec::new();
        for v in ts.latch() {
            if let Some(value) = ts.init(v) {
                init.push(v.lit().not_if(!value.try_constant()?));
            }
        }
        let mut solver = cadical::CaDiCaL::new();
        solver.new_var();
        solver.add_clause(&[Lit::TRUE]);
        let mut unroll = TransysUnroll::new(ts);
        for k in 0..=end {
            if self.is_interrupted() {
                break;
            }
            unroll.unroll_to(k);
            unroll.load_trans(&mut solver, k, true);
            let bad = unroll.lit_next(ts.bad[0], k);
            if k > depth {
                // All predecessors are safe. If even an arbitrary start
                // cannot reach bad at k, the property is k-inductive.
                if k >= first_step && solver.solve_limited(&[bad], budget) == Some(false) {
                    self.induction_depth = Some(k);
                    return Some(McResult::UNSAT);
                }
                init.push(bad);
                if solver.solve_limited(&init, budget)? {
                    let trace = unroll.cex(&solver);
                    if trace.replay_complete(ts, true) == Some(0) {
                        self.simulated = Some(trace);
                        return Some(McResult::SAT(k));
                    }
                    return None;
                }
                init.pop();
            }
            solver.add_clause(&[!bad]);
        }
        None
    }
}
