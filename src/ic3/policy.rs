//! Choose the initial state representation and fallbacks before preprocessing.
use super::{IC3Config, Retry, clock, cofactor, explicit, reachable};
use crate::transys::{Transys, TransysIf};
use log::debug;

pub(super) fn compact_input_relation(ts: &Transys) -> bool {
    ts.constraint.is_empty()
        && ts.rel.num_var() <= 16384
        && ts.latch.len() >= 128
        && ts.input.len() >= 4 * ts.latch.len()
        && ts.init.len() * 8 < ts.latch.len()
}

impl IC3Config {
    fn prefer_concrete_ctg(&mut self) {
        self.ctg_limit = 8;
        self.ctg_max = 5;
        self.drop_po = false;
        self.preproc.scorr = false;
        self.preproc.frts = false;
        self.adaptive = false;
    }

    pub(super) fn adapt(&mut self, ts: &Transys) -> clock::Schedule {
        self.adaptive &= self.end == usize::MAX
            && self.prop.is_none()
            && ts.bad.len() == 1
            && ts.justice.is_empty()
            && self.ctg
            && !self.dynamic
            && !self.mab
            && !self.inn
            && !self.pred_prop
            && !self.abs_trans
            && !self.abs_cst
            && self.preproc.preproc
            && self.preproc.scorr
            && self.preproc.frts
            && self.drop_po
            && self.parent_lemma
            && !self.ctp
            && self.preproc.bve
            && self.ctg_max == 3
            && self.ctg_limit == 1;
        if !self.adaptive {
            return clock::Schedule::Disabled;
        }
        let latches = ts.latch.len();
        let inputs = ts.input.len();
        let constraints = ts.constraint.len();
        if constraints > latches {
            // Lifting a CTG requires justifying every constraint.
            self.ctg = false;
            // Independent input drivers have no shared next-state gates.
            // The relational search needs the original constraints intact.
            if explicit::direct_inputs(ts).is_some() {
                self.preproc.scorr = false;
                self.preproc.frts = false;
            }
        } else if constraints == 0 {
            // With a known reset and a property spanning most registers,
            // blocking a predecessor can remove many literals at once.
            // Keep these obligations in the original state variables.
            if latches >= 64 && inputs >= latches && ts.init.len() == latches {
                let bad = ts.rel.fanins([ts.bad[0].var()]);
                if ts.latch().filter(|v| bad.contains(v)).count() * 2 >= latches
                    && ts.init.values().all(|l| l.try_constant().is_some())
                {
                    self.prefer_concrete_ctg();
                    return clock::Schedule::Disabled;
                }
            }
            if inputs >= 128
                && (inputs * 4 >= latches * 3
                    || (ts.init.len() * 4 >= latches * 3 && inputs * 4 >= latches))
            {
                // In input-heavy circuits, reason directly about state-only gates.
                self.inn = true;
                // Keep CTG for substantial state cones. Removing it can
                // replace a few expensive steps with many weaker lemmas.
                // Compact relations with few known initial bits can also
                // afford CTG. It often avoids many subsequent cubes.
                self.ctg = inputs <= 2 * latches || compact_input_relation(ts);
                // When a small fully initialized machine has as many
                // inputs as latches, keep internal-signal cubes cheap.
                if inputs >= latches && ts.init.len() == latches && ts.rel.num_var() <= 4096 {
                    self.ctg_max = 1;
                }
            } else if ts.init.len() * 8 < latches || (latches <= 128 && ts.init.len() * 2 < latches)
            {
                // With a weak initial condition we have fewer literals to keep
                // cubes disjoint from init. Spend more work blocking CTGs.
                self.drop_po = false;
                if latches >= 16384 && inputs * 32 < latches {
                    // Repeated CTG attempts on large memories can dominate
                    // lifting. Learn the effort per cube from past attempts.
                    self.mab = true;
                } else {
                    self.ctg_limit = 15;
                    self.ctg_max = 5;
                }
            }
        } else if constraints * 16 > latches
            // Avoid paying the refinement cost on small input-heavy cones.
            && !(ts.rel.num_var() <= 1024 && inputs * 5 >= 2 * latches)
        {
            self.abs_cst = true;
            self.abs_trans = true;
            self.dynamic = true;
            self.drop_po = false;
        }
        // On weakly initialized states with wide input vectors, lifting
        // CTGs through the full transition relation can cost more than
        // ordinary literal deletion. Start with the concrete strategy
        // directly instead of rebuilding the same circuit after a retry.
        if latches >= 4096
            && inputs * 4 >= latches
            && inputs < 4096 // Keep the wide-input reachability probe.
            && ts.init.len() * 16 < latches
            && constraints > 0
            && constraints * 16 <= latches
        {
            self.ctg = false;
            self.preproc.scorr = false;
            self.preproc.frts = false;
            // Retain the stage-history induction probe for pipelines.
            self.adaptive = crate::transys::pipeline::Pipeline::read(ts).is_some();
            return clock::Schedule::Disabled;
        }
        // When a narrow property expands to most registers in one step,
        // restarting after a few difficult cubes loses much of the same
        // work. Keep the path probes for properties that already read a
        // large part of the state, e.g. data integrity checks on arrays.
        if latches >= 4096
            && inputs * 4 < latches
            && inputs * 32 >= latches
            && constraints > 0
            && constraints * 16 <= latches
        {
            let bad = ts.rel.fanins([ts.bad[0].var()]);
            let roots: Vec<_> = ts.latch().filter(|v| bad.contains(v)).collect();
            if roots.len() * 4 < latches {
                let previous = ts.rel.fanins(roots.iter().map(|v| ts.next(v.lit()).var()));
                if ts.latch().filter(|v| previous.contains(v)).count() * 2 >= latches {
                    self.prefer_concrete_ctg();
                    // The very first predecessor can reach most registers.
                    // Try eliminating a clock phase before that expansion.
                    return clock::Schedule::BeforeBlocking;
                }
            }
        }
        // Eliminating gates shared by many data paths can turn a small
        // fan-in into very long clauses on wide, sparsely constrained state.
        if latches >= 1024 && inputs * 32 < latches && constraints > 0 && constraints * 64 < latches
        {
            // In large arrays with very little logic per bit the cone of
            // influence can remove most of the array before elimination.
            if inputs >= 128 && ts.rel.num_var() < 3 * latches {
                self.inn = true;
                self.ctg_max = 1;
            } else {
                self.preproc.bve = false;
            }
        }
        if self.inn
            || self.abs_cst
            || latches >= 4096
            // Sparse constraints on a wide input bus leave many independent
            // next-state values. Try blocking before paying for sequential
            // equivalence and functional reduction of the entire circuit.
            || (latches >= 1024
                && (512..latches).contains(&inputs)
                && constraints > 0
                && constraints * 64 < latches)
            || explicit::words::candidate(ts)
            || cofactor::mirror_candidate(ts)
            || reachable::eligible(ts)
            || (constraints > 0 && ts.rel.num_var() > 128 * latches && latches >= 128)
            || (self.ctg_limit > 1 && ts.init.len() * 8 < latches && latches <= 512)
            || (constraints > 0
                && inputs * 4 < latches
                && (latches > 2048 || inputs * 16 < latches || constraints * 64 >= latches))
        {
            // On small input-heavy cones, merging equivalent state bits
            // before abstraction costs little. Avoid the same pass on wide
            // datapaths where it changes the order of expensive refinements.
            self.preproc.scorr = self.abs_cst && inputs * 3 >= latches && ts.rel.num_var() <= 1024;
            self.preproc.frts = false;
        }
        debug!(
            "adaptive IC3: inn={} ctg={} scorr={} frts={}",
            self.inn, self.ctg, self.preproc.scorr, self.preproc.frts
        );
        clock::Schedule::AtStall
    }

    pub(super) fn retry_policy(&mut self, ts: &Transys) -> Option<(usize, Retry)> {
        // On wide constrained circuits, defer expensive sequential
        // equivalence checks until both generalizers have been tried.
        if self.adaptive
            && !self.abs_cst
            && !ts.constraint.is_empty()
            && ts.latch.len() >= 4096
            && ts.input.len() * 32 >= ts.latch.len()
        {
            self.dynamic = true;
            self.drop_po = false;
            if ts.input.len() * 4 < ts.latch.len() {
                Some((1280, Retry::InternalThenScorr))
            } else {
                Some((256, Retry::BasicThenScorr))
            }
        } else if self.adaptive
            && !self.inn
            && ts.constraint.is_empty()
            && ts.init.len() * 8 < ts.latch.len()
            && ts.latch.len() < 4096
        {
            Some((3072, Retry::Basic))
        } else {
            None
        }
    }
}
