//! Run optional searches at the point their prerequisites become available.
//! Keep this plan across concrete restarts, just like the proven safe prefix.
//! Every method returns None on a miss. Only the frame loop advances depth.
use super::{
    Evidence, IC3, clock, guided, interleave, policy::compact_input_relation, reachable, sampled,
};
use crate::{BlCex, BlProof, transys::Transys};
use log::info;

// These searches need only the input transition system. Either can return
// a replayed trace before the first frame or run in the ordinary search plan.
pub(super) struct TraceSearch<'a, F> {
    pub(super) ts: &'a Transys,
    pub(super) cfg: &'a super::IC3Config,
    pub(super) interrupted: F,
}

impl<F: Fn() -> bool> TraceSearch<'_, F> {
    pub(super) fn run(&self) -> Option<BlCex> {
        self.cycle_cex().or_else(|| self.simulate_cex())
    }
}

pub(super) struct SearchPlan {
    compact: bool,
    bounds_at: Option<usize>,
    occupancy_pending: bool,
    sampling: Option<sampled::Schedule>,
}

impl SearchPlan {
    pub(super) fn new(engine: &IC3) -> Self {
        let compact = engine.cfg.adaptive && engine.cfg.inn && compact_input_relation(&engine.ots);
        // Give small input-driven loops a few cheap frames before testing word ranges.
        let defer_ranges = engine.cfg.adaptive
            && engine.ots.init.len() == 2
            && engine.ots.constraint.is_empty()
            && (compact || engine.ots.input.len() > 8 * engine.ots.latch.len())
            && engine.ots.input.len() <= 32 * engine.ots.latch.len();
        Self {
            compact,
            bounds_at: defer_ranges.then_some(if compact { 8 } else { 5 }),
            occupancy_pending: engine.cfg.adaptive && !engine.ots.constraint.is_empty(),
            sampling: None,
        }
    }

    pub(super) fn start(&self, engine: &mut IC3) -> Option<Evidence> {
        if let Some(proof) = engine.clock_projection() {
            return Some(proof);
        }
        if engine.clock_search == clock::Schedule::BeforeBlocking
            && let Some(result) = engine.try_clock()
        {
            return Some(result);
        }
        if let Some(path) = engine.affine_trace() {
            info!(
                "IC3 verified a counterexample with affine segments at depth {}",
                path.depth()
            );
            return Some(Evidence::Sequence(path));
        }
        if let Some(proof) = engine.product_proof() {
            info!("IC3 proved a modular product invariant");
            return Some(Evidence::proof(proof));
        }
        if let Some(result) = engine.guarded_induction() {
            return Some(result);
        }
        if let Some(trace) = engine.find_trace(self.compact) {
            info!(
                "IC3 search found a concrete trace at depth {}",
                trace.len() - 1
            );
            return Some(Evidence::Trace(trace));
        }
        engine.find_closure().or_else(|| {
            let proof = engine.strengthen(self.bounds_at.is_some())?;
            info!("IC3 proved a strengthened invariant");
            Some(Evidence::proof(proof))
        })
    }

    pub(super) fn before_block(&mut self, engine: &IC3) -> Option<Evidence> {
        // Let ordinary blocking settle cheap properties sharing a counter.
        if self.occupancy_pending && engine.statistic.num_down >= 1024 {
            self.occupancy_pending = false;
            return engine.occupancy_proof().map(Evidence::proof);
        }
        None
    }

    pub(super) fn after_depth(&mut self, engine: &IC3, depth: usize) -> Option<Evidence> {
        if let Some(trace) = engine.probe_pipeline(depth) {
            info!("IC3 replayed a pipeline trace at depth {}", trace.len() - 1);
            return Some(Evidence::Trace(trace));
        }
        if self.bounds_at == Some(depth)
            && let Some(proof) = engine.bounds_proof()
        {
            return Some(Evidence::proof(proof));
        }
        if depth == 1 {
            self.sampling = engine.sample_schedule();
        }
        engine
            .sampled_induction(depth, &mut self.sampling)
            .map(Evidence::proof)
            .or_else(|| engine.try_induction(depth))
    }
}

impl IC3 {
    // Run a due probe first. A pending wide query can use the paired model.
    pub(super) fn probe_blocking(&mut self) -> Option<Evidence> {
        if let Some(trace) = self.probe_cex() {
            return Some(trace);
        }
        if self.clock_due() {
            return self.try_clock();
        }
        None
    }

    pub(super) fn trace_search(&self) -> TraceSearch<'_, impl Fn() -> bool> {
        TraceSearch {
            ts: &self.ots,
            cfg: &self.cfg,
            interrupted: || self.is_interrupted(),
        }
    }

    fn find_trace(&self, compact: bool) -> Option<BlCex> {
        self.explicit_cex()
            .or_else(|| {
                (!self.tried_original_trace)
                    .then(|| self.trace_search().run())
                    .flatten()
            })
            .or_else(|| self.search_initial_states())
            .or_else(|| {
                // Try every input symbolically before specializing words.
                compact
                    .then(|| guided::shallow(&self.ots, || self.is_interrupted()))
                    .flatten()
            })
            .or_else(|| self.probe_words())
            .or_else(|| self.probe_wide_inputs())
            .or_else(|| {
                if !compact && self.ots.rel.num_var() >= 8192 {
                    self.probe_relational(6)
                } else {
                    None
                }
            })
    }

    fn find_closure(&self) -> Option<Evidence> {
        if self.cfg.adaptive
            && let Some(closure) = interleave::prove(&self.ots, || self.is_interrupted())
        {
            return Some(Evidence::Interleaved(closure));
        }
        if self.cfg.adaptive
            && !self.ts.latch.is_empty()
            && (reachable::eligible(&self.ots) || reachable::compact(&self.ots))
            && let Some(states) = self.reachable_states()
        {
            info!("IC3 found a closed set of {} states", states.len());
            return Some(Evidence::Reachable(states));
        }
        None
    }

    fn strengthen(&self, defer_ranges: bool) -> Option<BlProof> {
        self.explicit_proof()
            .or_else(|| self.word_partition_proof())
            .or_else(|| self.cofactor_proof())
            .or_else(|| self.ternary_proof())
            .or_else(|| self.cut_proof())
            .or_else(|| {
                if defer_ranges {
                    None
                } else {
                    self.bounds_proof()
                }
            })
            .or_else(|| self.reset_proof())
            .or_else(|| self.ring_proof())
            .or_else(|| self.projected_proof())
    }
}
