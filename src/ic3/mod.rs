use crate::{
    BlCex, BlProof, Engine, EngineBase, McBlCertificate, McCertificate, McResult, McState,
    MpMcResult,
    config::{EngineConfig, EngineConfigBase, PreprocConfig},
    gipsat::{SolverStatistic, TransysSolver},
    ic3::{block::BlockResult, localabs::LocalAbs, predprop::PredProp},
    transys::{
        Transys, TransysCtx, TransysIf, certify::Restore, lift::TsLift, unroll::TransysUnroll,
    },
    ui::UiRenderer,
};
use activity::Activity;
use clap::{ArgAction, Args, Parser};
use derive_more::{Deref, DerefMut};
use frame::Frames;
use giputils::{TerminateCtrl, logger::IntervalLogger, ptr::Grc};
use log::{Level, debug, info, trace};
use logicrs::{Lit, LitOrdVec, LitVec, LitVvec, Var, VarMap, VarSymbols, satif::Satif};
use proofoblig::{ProofObligation, ProofObligationQueue};
use rand::{SeedableRng, rngs::StdRng};
use serde::{Deserialize, Serialize};
use std::{ops::Deref, sync::Arc, time::Instant};
use utils::Statistic;

mod activity;
mod affine;
mod auxv;
mod block;
mod bounds;
mod clock;
mod cofactor;
mod cycle;
mod explicit;
mod frame;
mod group;
mod guided;
pub(crate) use guided::build;
mod induction;
mod interleave;
mod localabs;
mod mab;
mod mic;
mod occupancy;
mod offset;
mod predprop;
mod proofoblig;
mod propagate;
mod reachable;
mod reset;
mod sampled;
mod sim;
mod solver;
mod ternary;
mod ui;
mod utils;

#[cfg(test)]
mod tests;

#[derive(Args, Clone, Debug, Serialize, Deserialize, Deref, DerefMut)]
pub struct IC3Config {
    #[deref]
    #[deref_mut]
    #[command(flatten)]
    pub base: EngineConfigBase,

    #[command(flatten)]
    pub preproc: PreprocConfig,

    /// Adapt generalization and bounded counterexample search to the transition system
    #[arg(long, action = ArgAction::Set, default_value_t = true)]
    #[serde(default)]
    pub adaptive: bool,

    /// dynamic generalization
    #[arg(long = "dynamic", default_value_t = false)]
    pub dynamic: bool,

    /// contextual-MAB (LinUCB) adaptive generalization (A-IC3)
    #[arg(long = "mab", default_value_t = false)]
    pub mab: bool,

    /// LinUCB exploration parameter alpha
    #[arg(long = "mab-alpha", default_value_t = 1.0)]
    pub mab_alpha: f64,

    /// LinUCB regularization parameter lambda
    #[arg(long = "mab-lambda", default_value_t = 0.1)]
    pub mab_lambda: f64,

    /// counterexample to generalization
    #[arg(long = "ctg", action = ArgAction::Set, default_value_t = true)]
    pub ctg: bool,

    /// max number of ctg
    #[arg(long = "ctg-max", default_value_t = 3)]
    pub ctg_max: usize,

    /// ctg limit
    #[arg(long = "ctg-limit", default_value_t = 1)]
    pub ctg_limit: usize,

    /// counterexample to propagation
    #[arg(long = "ctp", default_value_t = false)]
    pub ctp: bool,

    /// internal signals (FMCAD'21 https://doi.org/10.34727/2021/isbn.978-3-85448-046-4_14)
    #[arg(long = "inn", default_value_t = false)]
    pub inn: bool,

    /// abstract constrains
    #[arg(long = "abs-cst", default_value_t = false)]
    pub abs_cst: bool,

    /// abstract trans
    #[arg(long = "abs-trans", default_value_t = false)]
    pub abs_trans: bool,

    /// dropping proof-obligation (off by default with dynamic or mab)
    #[arg(
        long = "drop-po", action = ArgAction::Set, default_value_t = true,
        default_value_ifs([("dynamic", "true", "false"), ("mab", "true", "false")]),
    )]
    pub drop_po: bool,

    /// full assignment of last bad (internal parameter)
    #[arg(skip)]
    pub full_bad: bool,

    /// abstract array
    #[arg(long = "abs-array", default_value_t = false)]
    pub abs_array: bool,

    /// finding parent lemma in mic (CAV'23 https://doi.org/10.1007/978-3-031-37703-7_14)
    #[arg(long = "parent-lemma", action = ArgAction::Set, default_value_t = true)]
    pub parent_lemma: bool,

    /// predicate property
    #[arg(long = "pred-prop", default_value_t = false)]
    pub pred_prop: bool,

    /// Local proof (internal parameter)
    #[arg(skip)]
    pub local_proof: bool,
}

impl Default for IC3Config {
    fn default() -> Self {
        let cfg = EngineConfig::parse_from(["", "ic3"]);
        cfg.into_ic3().unwrap()
    }
}

fn compact_input_relation(ts: &Transys) -> bool {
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

    fn adapt(&mut self, ts: &Transys) -> clock::Schedule {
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

    fn validate(&self) {
        assert!(
            !(self.dynamic && self.drop_po),
            "cannot enable both dynamic and drop-po"
        );
        assert!(
            !(self.mab && self.drop_po),
            "cannot enable both mab and drop-po"
        );
        if self.inn {
            let pre = "cannot enable both inn and";
            assert!(
                !(self.abs_cst || self.abs_trans),
                "{pre} (abs_cst or abs_trans)"
            );
            assert!(!self.pred_prop, "{pre} pred-prop");
        }
        assert!(!self.full_bad, "full-bad can't be used now");
        if self.local_proof {
            assert!(self.pred_prop, "local-proof should used with pred-prop");
            assert!(
                self.prop.is_some(),
                "A property ID must be specified for local proof."
            );
        }
    }
}

#[derive(Clone, Copy)]
enum Retry {
    Basic,
    InternalThenScorr,
    BasicThenScorr,
    Scorr,
}

#[derive(Deref, DerefMut)]
pub struct IC3 {
    #[deref]
    #[deref_mut]
    pub base: EngineBase,
    cfg: IC3Config,
    ts: Grc<Transys>,
    #[allow(unused)]
    symbols: VarSymbols,
    tsctx: Grc<TransysCtx>,
    solvers: Vec<TransysSolver>,
    inf_solver: TransysSolver,
    ts_top_lv: VarMap<usize>,
    lift: TsLift,
    frame: Frames,
    obligations: ProofObligationQueue,
    activity: Activity,
    statistic: Statistic,
    localabs: LocalAbs,
    simulated: Option<BlCex>,
    induction_depth: Option<usize>,
    strengthened: Option<BlProof>,
    reachable: Option<Vec<Vec<Lit>>>,
    interleaved: Option<interleave::Closure>,
    retry: Option<(usize, Retry)>,
    down_at_extend: usize,
    clock_search: clock::Schedule,
    clock_invariant: Option<LitVvec>,
    wide_probe: Option<Box<Transys>>,
    ots: Transys,
    rst: Restore,
    auxiliary_var: Vec<Var>,
    predprop: Option<PredProp>,
    mab: mab::CtxMab,

    rng: StdRng,
    filog: IntervalLogger,
    /// Largest depth shown to have no counterexample.
    completed_depth: Option<usize>,
    renderer: Option<UiRenderer>,
}

impl IC3 {
    fn deep_stall(&self, recent: usize) -> bool {
        self.solvers.len() > 12 && recent >= 4096 && recent >= self.statistic.num_down.div_ceil(2)
    }

    // A stall on a single deep frame is unlikely to improve by adding
    // internal gates. Move straight to sequential correspondence there.
    // For less concentrated work, try a short concrete lookahead before
    // discarding the prepared cone. All failed probes leave the retry intact.
    fn retry_probe(&mut self) -> Option<usize> {
        let (budget, Retry::InternalThenScorr) = self.retry? else {
            return None;
        };
        let recent = self.statistic.num_down - self.down_at_extend;
        if self.deep_stall(recent) {
            self.retry = Some((budget, Retry::Scorr));
            return None;
        }
        if recent < 4096 || self.level() < 8 || recent >= self.statistic.num_down.div_ceil(2) {
            return None;
        }
        let depth = self.level() + 6;
        if depth > 32 || self.ts.rel.num_var() > 500_000 / depth {
            return None;
        }
        let trace = self.wide_lookahead((*self.ts).clone(), depth)?;
        self.simulated = Some(trace);
        info!("IC3 replayed a counterexample before restart at depth {depth}");
        Some(depth)
    }

    // Rebuild all search state when changing the variable mapping. Keep the
    // original deadline, result, termination control and certificate tracers.
    fn restart_concrete(&mut self) {
        let mut cfg = self.cfg.clone();
        cfg.adaptive = false;
        let retry = self.retry.take().map(|(_, how)| how);
        cfg.preproc.preproc = retry.is_some();
        cfg.preproc.scorr = matches!(retry, Some(Retry::Scorr));
        cfg.preproc.frts = false;
        cfg.inn = matches!(retry, Some(Retry::InternalThenScorr));
        cfg.ctg = cfg.inn || matches!(retry, None | Some(Retry::Scorr));
        // For internal gates, one blocked CTG can justify many latch bits.
        // Keep the recursion shallow before falling back to scorr.
        cfg.ctg_max = if cfg.inn { 1 } else { 3 };
        cfg.abs_trans = false;
        cfg.abs_cst = false;
        cfg.dynamic = false;
        // At a deep frame dominated by unsuccessful literal deletion,
        // vary the generalization effort after sequential simplification.
        cfg.mab =
            cfg.preproc.scorr && self.deep_stall(self.statistic.num_down - self.down_at_extend);
        cfg.preproc.frts = cfg.mab;
        cfg.drop_po = !cfg.mab;
        info!(
            "IC3 restarting concrete search with scorr={}",
            cfg.preproc.scorr
        );
        let mut fresh = Self::new(cfg, self.ots.clone(), std::mem::take(&mut self.symbols));
        std::mem::swap(&mut fresh.base, &mut self.base);
        std::mem::swap(&mut fresh.statistic, &mut self.statistic);
        let budget = match retry {
            Some(Retry::InternalThenScorr | Retry::BasicThenScorr) => Some(2560),
            _ => None,
        };
        fresh.retry = budget.map(|n| (fresh.statistic.num_mic + n, Retry::Scorr));
        fresh.renderer = self.renderer.take();
        fresh.completed_depth = self.completed_depth;
        *self = fresh;
    }

    /// Terminated via `ctrl` or past `cfg.time_limit`.
    fn is_interrupted(&self) -> bool {
        self.ctrl.is_terminated()
            || self
                .cfg
                .time_limit
                .is_some_and(|limit| self.statistic.time.time().as_secs() >= limit)
    }

    /// Records that no counterexample exists up to `depth`. Returns the final
    /// result if `depth` is the bound.
    fn complete_depth(&mut self, depth: usize) -> Option<McResult> {
        if self.completed_depth.is_some_and(|d| d >= depth) {
            return None;
        }
        self.completed_depth = Some(depth);
        let result = McResult::Unknown(Some(depth));
        self.set_result(0, result);
        if depth < self.cfg.end {
            return None;
        }
        info!("IC3 reached bound {depth}, stopping search");
        self.finish_progress(result);
        Some(result)
    }

    fn finish_with_result(&mut self, result: McResult) -> MpMcResult {
        self.set_result(0, result);
        if self.tracer.need_cert() && !result.is_unknown() {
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

    #[inline]
    pub fn level(&self) -> usize {
        self.solvers.len() - 1
    }

    fn extend(&mut self) {
        self.down_at_extend = self.statistic.num_down;
        let nl = self.solvers.len();
        debug!("extending IC3 to level {nl}");
        if let Some(predprop) = self.predprop.as_mut() {
            predprop.extend(self.frame.inf.iter().map(|l| l.as_litvec()));
        }
        let solver = self.inf_solver.clone();
        self.solvers.push(solver);
        self.frame.extend();
        if self.level() == 0 {
            for init in self.tsctx.init.clone() {
                self.add_lemma(0, !init, true, None);
            }
            let init: LitVec = self
                .tsctx
                .latch
                .iter()
                .filter(|l| self.tsctx.init_map[**l].is_none())
                .filter_map(|l| {
                    self.solvers[0]
                        .sat_value(l.lit())
                        .map(|v| l.lit().not_if(!v))
                })
                .collect();
            for i in init {
                self.ts.add_init(i.var(), Lit::constant(i.polarity()));
                self.tsctx.add_init(i.var(), Lit::constant(i.polarity()));
            }
        }
    }
}

impl IC3 {
    pub fn new(mut cfg: IC3Config, mut ts: Transys, symbols: VarSymbols) -> Self {
        cfg.validate();
        let clock_search = cfg.adapt(&ts).for_system(&ts);
        // On wide constrained circuits, defer expensive sequential
        // equivalence checks until both generalizers have been tried.
        let retry = if cfg.adaptive
            && !cfg.abs_cst
            && !ts.constraint.is_empty()
            && ts.latch.len() >= 4096
            && ts.input.len() * 32 >= ts.latch.len()
        {
            cfg.dynamic = true;
            cfg.drop_po = false;
            if ts.input.len() * 4 < ts.latch.len() {
                Some((1280, Retry::InternalThenScorr))
            } else {
                Some((256, Retry::BasicThenScorr))
            }
        } else if cfg.adaptive
            && !cfg.inn
            && ts.constraint.is_empty()
            && ts.init.len() * 8 < ts.latch.len()
            && ts.latch.len() < 4096
        {
            Some((3072, Retry::Basic))
        } else {
            None
        };
        let ots = ts.clone();
        if let Some(prop) = cfg.prop {
            if !cfg.local_proof {
                ts.bad = LitVec::from(ts.bad[prop]);
            }
        } else {
            ts.compress_bads();
        }
        let rst = Restore::new(&ts);
        let rng = StdRng::seed_from_u64(cfg.rseed);
        let statistic = Statistic::default();
        let (mut ts, mut rst) = ts.preproc(&cfg.preproc, rst);
        if cfg.adaptive && !cfg.inn && !cfg.preproc.scorr {
            group::reduce(&mut ts, &mut rst);
        }
        let wide_probe = (cfg.adaptive
            && cfg.inn
            && !ts.constraint.is_empty()
            && ts.latch.len() >= 8192
            && ts.rel.num_var() <= 50_000
            && ts.init.values().all(|l| l.try_constant().is_some()))
        .then(|| Box::new(ts.clone()));
        ts.remove_gate_init(&mut rst);
        let ts_top_lv = ts.rel.level();
        if cfg.inn {
            let mut u = TransysUnroll::new(&ts);
            u.unroll();
            ts = u.internal_signals();
        }
        let ts = Grc::new(ts);
        let predprop = if cfg.pred_prop {
            let mut uts = TransysUnroll::new(ts.deref());
            uts.unroll();
            Some(PredProp::new(
                uts,
                cfg.local_proof.then(|| cfg.prop.unwrap()),
            ))
        } else {
            None
        };
        let tsctx = Grc::new(ts.ctx());
        let activity = Activity::new(&tsctx);
        let frame = Frames::new(&tsctx);
        let inf_solver = TransysSolver::new(&tsctx);
        let lift = TsLift::new(TransysUnroll::new(&ts));
        let localabs = LocalAbs::new(&ts, &cfg);
        let mab = mab::CtxMab::new(cfg.mab_alpha, cfg.mab_lambda);
        Self {
            base: EngineBase::new(1),
            ts,
            symbols,
            tsctx,
            activity,
            solvers: Vec::new(),
            inf_solver,
            lift,
            ts_top_lv,
            statistic,
            obligations: ProofObligationQueue::new(),
            frame,
            localabs,
            simulated: None,
            induction_depth: None,
            strengthened: None,
            reachable: None,
            interleaved: None,
            retry,
            down_at_extend: 0,
            clock_search,
            clock_invariant: None,
            cfg,
            wide_probe,
            auxiliary_var: Vec::new(),
            ots,
            rst,
            predprop,
            mab,
            rng,
            filog: Default::default(),
            completed_depth: None,
            renderer: None,
        }
    }

    pub fn invariant(&mut self) -> Vec<LitVec> {
        self.inner_invariant()
            .iter()
            .map(|l| l.filter_map(|l| self.rst.try_restore(l)))
            .collect()
    }

    /// Replaces the termination control, so that an engine wrapping several IC3
    /// instances can stop any of them through one handle.
    pub fn set_ctrl(&mut self, ctrl: Arc<dyn TerminateCtrl>) {
        self.ctrl = ctrl;
    }
}

impl Engine for IC3 {
    fn check(&mut self) -> MpMcResult {
        if self.predprop.is_some() {
            self.tracer.trace_state(0, McState::Running(Some(0)));
            if !self.prep_prop_base() {
                return self.finish_with_result(McResult::SAT(0));
            }
            if self.complete_depth(0).is_some() {
                return self.finish_checking();
            }
        }
        self.extend();
        if self.queue_proof() || self.constant_clock_proof() {
            return self.finish_with_result(McResult::UNSAT);
        }
        if self.clock_search == clock::Schedule::BeforeBlocking
            && let Some(result) = self.try_clock()
        {
            return self.finish_with_result(result);
        }
        if let Some((depth, path)) = self.affine_trace() {
            info!("IC3 verified a counterexample with affine segments at depth {depth}");
            let result = McResult::SAT(depth);
            self.set_result(0, result);
            self.tracer.trace_sequence(&path);
            self.finish_progress(result);
            return self.finish_checking();
        }
        if let Some(proof) = self.product_proof() {
            info!("IC3 proved a modular product invariant");
            self.strengthened = Some(proof);
            return self.finish_with_result(McResult::UNSAT);
        }
        if let Some(result) = self.guarded_induction() {
            return self.finish_with_result(result);
        }
        let compact = self.cfg.adaptive && self.cfg.inn && compact_input_relation(&self.ots);
        if let Some(trace) = self
            .explicit_cex()
            .or_else(|| self.cycle_cex())
            .or_else(|| self.simulate_cex())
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
        {
            let depth = trace.len() - 1;
            info!("IC3 search found a concrete trace at depth {depth}");
            self.simulated = Some(trace);
            return self.finish_with_result(McResult::SAT(depth));
        }
        if self.cfg.adaptive
            && let Some(closure) = interleave::prove(&self.ots, || self.is_interrupted())
        {
            self.interleaved = Some(closure);
            return self.finish_with_result(McResult::UNSAT);
        }
        if self.cfg.adaptive
            && !self.ts.latch.is_empty()
            && (reachable::eligible(&self.ots) || reachable::compact(&self.ots))
            && let Some(states) = self.reachable_states()
        {
            info!("IC3 found a closed set of {} states", states.len());
            self.reachable = Some(states);
            return self.finish_with_result(McResult::UNSAT);
        }
        // A few frames often settle small input-driven control loops.
        // Delay the pairwise word range checks until that cheap search
        // has had a chance. Very wide relations benefit immediately.
        let defer_ranges = self.cfg.adaptive
            && self.ots.init.len() == 2
            && self.ots.constraint.is_empty()
            && (compact || self.ots.input.len() > 8 * self.ots.latch.len())
            && self.ots.input.len() <= 32 * self.ots.latch.len();
        if let Some(proof) = self
            .explicit_proof()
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
        {
            info!("IC3 proved a strengthened invariant");
            self.strengthened = Some(proof);
            return self.finish_with_result(McResult::UNSAT);
        }
        self.render_progress();
        let mut sampling = None;
        let mut occupancy_pending = self.cfg.adaptive && !self.ots.constraint.is_empty();
        'frames: loop {
            let depth = self.level() + usize::from(self.predprop.is_some());
            if self.completed_depth.is_none_or(|d| depth > d) {
                self.tracer.trace_state(0, McState::Running(Some(depth)));
            }
            let start = Instant::now();
            debug!("blocking phase begin");
            loop {
                // Cheap properties often share a counter with hard ones.
                // Let ordinary blocking finish them before building a second model.
                if occupancy_pending && self.statistic.num_down >= 1024 {
                    occupancy_pending = false;
                    if let Some(proof) = self.occupancy_proof() {
                        self.strengthened = Some(proof);
                        return self.finish_with_result(McResult::UNSAT);
                    }
                }
                let terminal = match self.block(None) {
                    BlockResult::Restart => {
                        self.statistic.block.overall_time += start.elapsed();
                        if let Some(depth) = self.retry_probe() {
                            return self.finish_with_result(McResult::SAT(depth));
                        }
                        if let Some(result) = self.try_clock() {
                            return self.finish_with_result(result);
                        }
                        self.restart_concrete();
                        self.extend();
                        continue 'frames;
                    }
                    BlockResult::Failure(depth) => Some(McResult::SAT(depth)),
                    BlockResult::Proved => Some(McResult::UNSAT),
                    BlockResult::OverallTimeLimitExceeded => {
                        Some(McResult::Unknown(self.completed_depth))
                    }
                    _ => None,
                };
                if let Some(result) = terminal {
                    self.statistic.block.overall_time += start.elapsed();
                    return self.finish_with_result(result);
                }
                if let Some((bad, inputs)) = self.get_bad() {
                    debug!("bad state found in frame {}", self.level());
                    trace!("bad = {bad}");
                    let bad = LitOrdVec::new(bad);
                    let depth = inputs.len() - 1;
                    self.add_obligation(ProofObligation::new(
                        self.level(),
                        bad,
                        inputs,
                        depth,
                        None,
                    ))
                } else {
                    break;
                }
            }
            debug!("blocking phase end");
            self.statistic.block.overall_time += start.elapsed();
            self.filog.log(Level::Info, self.frame.statistic(true));
            let depth = self.level() + usize::from(self.predprop.is_some());
            if self.complete_depth(depth).is_some() {
                return self.finish_checking();
            }
            if let Some(trace) = self.probe_pipeline(depth) {
                let end = trace.len() - 1;
                info!("IC3 replayed a pipeline trace at depth {end}");
                self.simulated = Some(trace);
                return self.finish_with_result(McResult::SAT(end));
            }
            if defer_ranges
                && depth == if compact { 8 } else { 5 }
                && let Some(proof) = self.bounds_proof()
            {
                self.strengthened = Some(proof);
                return self.finish_with_result(McResult::UNSAT);
            }
            if depth == 1 {
                sampling = self.sample_schedule();
            }
            if self.sampled_induction(depth, &mut sampling).is_some() {
                return self.finish_with_result(McResult::UNSAT);
            }
            if let Some(result) = self.try_induction(depth) {
                return self.finish_with_result(result);
            }
            self.extend();
            self.render_progress();
            let start = Instant::now();
            let propagate = self.propagate(None);
            self.statistic.propagate.overall_time += start.elapsed();
            if propagate {
                if self.tracer.need_cert() {
                    info!("IC3 closed frames by propagation at level {}", self.level());
                }
                return self.finish_with_result(McResult::UNSAT);
            }
            self.propagate_to_inf();
            self.render_progress();
        }
    }

    fn set_ui(&mut self, renderer: UiRenderer) {
        self.renderer = Some(renderer);
    }

    fn statistic(&mut self) {
        self.statistic.num_auxiliary_var = self.auxiliary_var.len();
        if self.cfg.mab {
            info!("{}", self.mab.statistic());
        }
        info!("obligations: {}", self.obligations.statistic());
        info!("{}", self.frame.statistic(false));
        let statistic = self
            .solvers
            .iter()
            .fold(SolverStatistic::default(), |mut acc, s| {
                acc += *s.statistic();
                acc
            });
        info!("{statistic:#?}");
        info!("{:#?}", self.statistic);
    }
}

impl IC3 {
    pub fn proof(&mut self) -> BlProof {
        if let Some(proof) = &self.strengthened {
            return proof.clone();
        }
        if let Some(states) = &self.reachable {
            return self.reachable_proof(states);
        }
        if let Some(closure) = &self.interleaved {
            return closure.proof(&self.ots);
        }
        if let Some(cubes) = &self.clock_invariant {
            return crate::kind::Kind::induction_proof(self.ots.clone(), 2, cubes.clone(), 0);
        }
        if let Some(k) = self.induction_depth {
            return crate::kind::Kind::induction_proof(self.ots.clone(), k, LitVvec::new(), 0);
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
        if let Some(trace) = &self.simulated {
            return trace.clone();
        }
        let mut res = if let Some(res) = self.localabs.cex() {
            res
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
