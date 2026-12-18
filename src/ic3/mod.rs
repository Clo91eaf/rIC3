use crate::{
    Engine, EngineBase, McResult, McState, MpMcResult,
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
use evidence::Evidence;
use frame::Frames;
use giputils::{TerminateCtrl, logger::IntervalLogger, ptr::Grc};
use log::{Level, debug, info, trace};
use logicrs::{Lit, LitOrdVec, LitVec, Var, VarMap, VarSymbols, satif::Satif};
use proofoblig::{ProofObligation, ProofObligationQueue};
use rand::{SeedableRng, rngs::StdRng};
use search::SearchPlan;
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
pub mod delayed;
pub use guided::build_with_aig;
mod evidence;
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
mod policy;
mod predprop;
mod proofoblig;
mod propagate;
mod reachable;
mod reset;
mod sampled;
mod search;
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

impl IC3Config {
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
    evidence: Option<Evidence>,
    retry: Option<(usize, Retry)>,
    down_at_extend: usize,
    clock_search: clock::Schedule,
    paired_internal: bool,
    keep_repeated_cores: bool,
    tried_original_trace: bool,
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
    fn retry_probe(&mut self) -> Option<Evidence> {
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
        info!("IC3 replayed a counterexample before restart at depth {depth}");
        Some(Evidence::Trace(trace))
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
        let retry = cfg.retry_policy(&ts);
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
            evidence: None,
            retry,
            down_at_extend: 0,
            clock_search,
            paired_internal: false,
            keep_repeated_cores: false,
            tried_original_trace: false,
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
        let mut plan = SearchPlan::new(self);
        if let Some(evidence) = plan.start(self) {
            return self.finish_search(evidence);
        }
        self.render_progress();
        'frames: loop {
            let depth = self.level() + usize::from(self.predprop.is_some());
            if self.completed_depth.is_none_or(|d| depth > d) {
                self.tracer.trace_state(0, McState::Running(Some(depth)));
            }
            let start = Instant::now();
            debug!("blocking phase begin");
            loop {
                if let Some(evidence) = plan.before_block(self) {
                    return self.finish_search(evidence);
                }
                let terminal = match self.block(None) {
                    BlockResult::Restart => {
                        self.statistic.block.overall_time += start.elapsed();
                        if let Some(evidence) = self.retry_probe().or_else(|| self.try_clock()) {
                            return self.finish_search(evidence);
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
            if let Some(evidence) = plan.after_depth(self, depth) {
                return self.finish_search(evidence);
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
