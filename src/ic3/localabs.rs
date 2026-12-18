mod refine;

use super::{Evidence, IC3};
use crate::{
    BlCex,
    ic3::IC3Config,
    transys::{Transys, TransysIf, unroll::TransysUnroll},
};
use giputils::hash::{GHashMap, GHashSet};
use log::{debug, info};
use logicrs::{LitVec, Var, satif::Satif};
use rand::seq::SliceRandom;

// Schedule one query per batch of generalizations. The variable budget
// bounds the size of the unrolling even on very wide transition systems.
const PROBE_INTERVAL: usize = 32;
const FIRST_DEPTH: usize = 5;
const MAX_DEPTH: usize = 40;
const MAX_VARS: usize = 500_000;
const CONFLICT_BUDGET: i32 = 2_000;

#[derive(Clone, Copy)]
pub(super) enum ConeOrder {
    Backward,
    ForwardPolarized,
}

pub struct LocalAbs {
    // Lifting needs this set even when no bounded search will ever run.
    refine: GHashSet<Var>,
    probe_at: usize,
    probe_small: bool,
    pub(super) probe_pair: bool,
    bounded: Option<Box<BoundedSearch>>,
}

struct BoundedSearch {
    uts: TransysUnroll<Transys>,
    solver: cadical::CaDiCaL,
    kslv: usize,
    opt_rev: GHashMap<Var, Var>,
}

impl LocalAbs {
    pub fn new(ts: &Transys, cfg: &IC3Config) -> Self {
        let mut refine = GHashSet::new();
        refine.insert(Var::CONST);
        refine.extend(ts.bad.iter().map(|l| l.var()));
        if !cfg.abs_cst {
            refine.extend(ts.constraint.iter().map(|l| l.var()))
        }
        if !cfg.abs_trans {
            refine.extend(ts.next.values().map(|l| l.var()));
        }
        let probe_at = if !cfg.adaptive
            || cfg.inn
            || cfg.abs_cst
            || cfg.abs_trans
            || ts.constraint.is_empty()
            || ts.constraint.len() * 16 > ts.latch.len()
            // Large shift-register designs already get a deep simulation.
            || (ts.latch.len() >= 512 && ts.input.len() * 4 < ts.latch.len())
        {
            usize::MAX
        } else if (128..512).contains(&ts.latch.len()) && ts.rel.num_var() < 2048 {
            // A compact pipeline can discharge hundreds of cheap
            // clauses in less time than one speculative unrolling.
            8 * PROBE_INTERVAL
        } else {
            PROBE_INTERVAL
        };
        // Refinement and exponential lookahead are the only consumers of
        // this incremental solver. Standalone probes use their own cones.
        let bounded = (cfg.abs_cst || cfg.abs_trans || probe_at != usize::MAX)
            .then(|| Box::new(BoundedSearch::new(ts, cfg, &refine)));
        Self {
            refine,
            probe_at,
            probe_small: cfg.adaptive && cfg.inn,
            probe_pair: false,
            bounded,
        }
    }

    pub fn cex(&self) -> BlCex {
        let search = self.bounded.as_ref().expect("bounded counterexample");
        search.uts.cex(&search.solver)
    }

    #[inline]
    pub fn refine_has(&self, x: Var) -> bool {
        self.refine.contains(&x)
    }
}

impl BoundedSearch {
    fn new(ts: &Transys, cfg: &IC3Config, refine: &GHashSet<Var>) -> Self {
        let mut uts = TransysUnroll::new(ts);
        if cfg.abs_trans {
            uts.enable_optional_connect();
        }
        if cfg.abs_cst {
            uts.enable_optional_constraint();
        }
        let mut solver = cadical::CaDiCaL::new();
        uts.load_trans(&mut solver, 0, !cfg.abs_cst);
        uts.ts.load_init(&mut solver);
        let opt_rev: GHashMap<Var, Var> = uts.opt.iter().map(|(k, v)| (*v, *k)).collect();
        for r in refine.iter() {
            if let Some(o) = uts.opt.get(r) {
                solver.add_clause(&[o.lit()]);
            }
        }
        Self {
            uts,
            solver,
            kslv: 0,
            opt_rev,
        }
    }

    fn check(&mut self, mut assumps: LitVec, limited: bool) -> Refinement {
        let olen = assumps.len();
        assumps.extend(self.uts.lits_next(&self.uts.ts.bad, self.uts.num_unroll));
        let result = if limited {
            self.solver.solve_limited(&assumps, CONFLICT_BUDGET)
        } else {
            Some(self.solver.solve(&assumps))
        };
        match result {
            Some(true) => Refinement::Witness,
            Some(false) => {
                assumps.truncate(olen);
                assumps.retain(|&l| self.solver.unsat_has(l));
                Refinement::Core(assumps)
            }
            None => Refinement::Concrete,
        }
    }
}

enum Refinement {
    Witness,
    Core(LitVec),
    Concrete,
}

impl IC3 {
    // Sample exponentially spaced depths when blocking has accumulated work.
    // A failed or interrupted query says nothing about skipped depths. Only a
    // concrete trace can terminate IC3, leaving its frames untouched otherwise.
    pub(super) fn probe_cex(&mut self) -> Option<Evidence> {
        // Frame zero has propagated the known initial values. The last
        // pair covers steps 24 and 25. The caller replays both phases.
        const PAIR_DEPTH: usize = 12;
        if std::mem::take(&mut self.localabs.probe_pair)
            && self.ts.rel.num_var() <= 1_500_000 / (PAIR_DEPTH + 1)
            && let Some(trace) = self.search_ordered_cone(PAIR_DEPTH, ConeOrder::ForwardPolarized)
        {
            return Some(Evidence::Trace(trace));
        }
        if self.level() >= 16
            && let Some(cone) = self.wide_probe.take()
            && let Some(trace) = self.wide_lookahead(*cone, 25)
        {
            let depth = trace.len() - 1;
            info!("IC3 lookahead replayed a wide circuit at depth {depth}");
            return Some(Evidence::Trace(trace));
        }
        // Defer a longer unrolling on small relations until normal
        // generalization has had a chance to settle easy properties.
        if self.localabs.probe_small && self.statistic.num_mic >= 512 {
            self.localabs.probe_small = false;
            if self.ots.rel.num_var() < 8192
                && let Some(trace) = self.probe_relational(16)
            {
                return Some(Evidence::Trace(trace));
            }
        }
        if self.statistic.num_mic < self.localabs.probe_at {
            return None;
        }
        let level = self.level();
        let abs = self.localabs.bounded.as_mut()?;
        let mut depth = (abs.kslv * 2).max(FIRST_DEPTH);
        // A proved prefix can cover the first sample but leave the
        // second one open. Do not disable both when skipping the first.
        if depth == FIRST_DEPTH && self.completed_depth.is_some_and(|d| d >= depth) {
            depth *= 2;
        }
        self.localabs.probe_at = usize::MAX;
        // Keep shallow probes even if IC3 advances quickly. Deeper probes
        // are useful mainly when blocking stalls near the initial states.
        if self.completed_depth.is_some_and(|d| d >= depth)
            || (depth > 2 * FIRST_DEPTH && level > FIRST_DEPTH)
            || depth > MAX_DEPTH
            || abs.uts.ts.rel.num_var() > MAX_VARS / depth
        {
            return None;
        }
        abs.uts.unroll_to(depth);
        for k in abs.kslv + 1..=depth {
            abs.uts.load_trans(&mut abs.solver, k, true);
            // On a wide state with few inputs, search for runs of stable
            // inputs between sampled depths. These equalities only restrict
            // witness search and must never be used to prove safety.
            if abs.uts.input.len() * 4 < abs.uts.latch.len()
                && k > 3
                && k < depth
                && !(k - 3).is_multiple_of(16)
            {
                for input in abs.uts.input() {
                    let a = abs.uts.lit_next(input.lit(), k - 1);
                    let b = abs.uts.lit_next(input.lit(), k);
                    abs.solver.add_clause(&[a, !b]);
                    abs.solver.add_clause(&[!a, b]);
                }
            }
        }
        abs.kslv = depth;
        let bad = abs.uts.lit_next(abs.uts.ts.bad[0], depth);
        if abs.solver.solve_limited(&[bad], CONFLICT_BUDGET) == Some(true) {
            info!("IC3 lookahead found a counterexample at depth {depth}");
            return Some(Evidence::Bounded(depth));
        }
        self.localabs.probe_at = self.statistic.num_mic + PROBE_INTERVAL;
        None
    }

    pub(super) fn check_cex_by_bmc(&mut self, depth: usize) -> Option<bool> {
        debug!("localabs: checking cex by bmc with depth {depth}");
        let abs = self.localabs.bounded.as_mut()?;
        if self.cfg.adaptive
            && (depth > 64
                || (depth > 32 && depth > abs.kslv * 2)
                || self.ts.rel.num_var() > MAX_VARS / (depth + 1)
                || depth < abs.kslv)
        {
            return None;
        }
        abs.uts.unroll_to(depth);
        for k in abs.kslv + 1..=depth {
            abs.uts.load_trans(&mut abs.solver, k, !self.cfg.abs_cst);
        }
        abs.kslv = depth;
        let mut assump = LitVec::new();
        for (k, v) in abs.uts.opt.iter() {
            if !self.localabs.refine.contains(k) {
                assump.push(v.lit());
            }
        }
        assump.shuffle(&mut self.rng);
        match abs.check(assump, self.cfg.adaptive) {
            Refinement::Concrete => None,
            Refinement::Core(assump) => {
                for l in assump {
                    let ln = abs.opt_rev[&l.var()];
                    assert!(!self.localabs.refine.contains(&ln));
                    self.localabs.refine.insert(ln);
                    abs.solver.add_clause(&[l]);
                }
                info!("localabs: refine size: {}", self.localabs.refine.len());
                Some(false)
            }
            Refinement::Witness => {
                info!("localabs: cex checking passed");
                Some(true)
            }
        }
    }
}

impl IC3 {
    // On nearly combinational systems, try a one-step witness before
    // learning clauses. Assume a prefix of the inputs represents words,
    // sampling distinct values near a pivot in increasing distance order.
    // The remaining inputs and initial state stay symbolic.
    pub(super) fn probe_words(&self) -> Option<BlCex> {
        let ts = &self.ots;
        if !self.cfg.adaptive
            || ts.input.len() < 128
            || ts.input.len() <= 8 * ts.latch.len()
            || ts.rel.num_var() > MAX_VARS / 2
        {
            return None;
        }
        let mut solver = cadical::CaDiCaL::new();
        let mut unroll = TransysUnroll::new(ts);
        ts.load_init(&mut solver);
        unroll.load_trans(&mut solver, 0, true);
        unroll.unroll();
        unroll.load_trans(&mut solver, 1, true);
        let bad = unroll.lit_next(ts.bad[0], 1);
        let mut assumptions = vec![bad];
        for count in (4..=32).rev().step_by(4) {
            if count * 32 > ts.input.len() {
                continue;
            }
            for pivot in 0..32u32 {
                if self.is_interrupted() {
                    return None;
                }
                assumptions.truncate(1);
                for (j, word) in ts.input.chunks_exact(32).take(count).enumerate() {
                    let step = (j as u32).div_ceil(2);
                    let value = if j % 2 == 0 {
                        pivot.wrapping_sub(step)
                    } else {
                        pivot + step
                    };
                    assumptions.extend(
                        word.iter()
                            .enumerate()
                            .map(|(i, v)| v.lit().not_if(value & (1 << (31 - i)) == 0)),
                    );
                }
                if solver.solve_limited(&assumptions, 128) == Some(true) {
                    debug!("word probe matched a {count}-word prefix");
                    let trace = unroll.cex(&solver);
                    return (trace.replay_complete(ts, true) == Some(0)).then_some(trace);
                }
            }
        }
        None
    }

    // Some encodings track path validity with a bit updated from its
    // previous value and a reset latch. Following one SAT-selected path
    // only needs one copy of the transition relation. The validity bit
    // is a guess and is never asserted in the proof search.
    fn sample_valid_path(&self) -> Option<BlCex> {
        let ts = &self.ots;
        let valid_next = super::guided::validity_bit(ts)?;
        let mut solver = cadical::CaDiCaL::new();
        ts.load_trans(&mut solver, true);
        let mut state = LitVec::new();
        for v in ts.latch() {
            if let Some(init) = ts.init(v) {
                state.push(v.lit().not_if(!init.try_constant()?));
            }
        }
        let mut trace = BlCex::new();
        for _ in 0..=MAX_DEPTH {
            if self.is_interrupted() {
                return None;
            }
            state.push(ts.bad[0]);
            let hit = solver.solve_limited(&state, CONFLICT_BUDGET)?;
            if !hit {
                state.pop();
                state.push(valid_next);
                if !solver.solve_limited(&state, CONFLICT_BUDGET)? {
                    return None;
                }
            }
            trace.state.push(
                ts.latch()
                    .map(|v| solver.sat_value_lit(v))
                    .collect::<Option<_>>()?,
            );
            trace.input.push(
                ts.input()
                    .map(|v| solver.sat_value_lit(v))
                    .collect::<Option<_>>()?,
            );
            if hit {
                return (trace.replay_complete(ts, true) == Some(0)).then_some(trace);
            }
            state = ts
                .latch()
                .map(|v| Some(v.lit().not_if(!solver.sat_value(ts.next(v.lit()))?)))
                .collect::<Option<_>>()?;
            if trace.state.iter().any(|s| s == &state) {
                break;
            }
        }
        None
    }

    // In relational encodings most latches take the next input verbatim.
    // Unroll that relation before lifting cubes through the internal signals.
    // A negative answer only rules out the sampled witness, never the property.
    pub(super) fn probe_relational(&self, depth: usize) -> Option<BlCex> {
        let ts = &self.ots;
        let size = ts.rel.num_var();
        let n = ts.latch.len();
        if !self.cfg.adaptive
            || !self.cfg.inn
            || n < 128
            || ts.init.len() * 8 >= n
            || size > 1_750_000 / (depth + 1)
            || self.is_interrupted()
        {
            return None;
        }
        let inputs: GHashSet<_> = ts.input().collect();
        let driven: GHashSet<_> = ts
            .next
            .values()
            .map(|l| l.var())
            .filter(|v| inputs.contains(v))
            .collect();
        if driven.len() * 4 < n * 3 {
            return None;
        }
        if depth == 6
            && let Some(trace) = self.sample_valid_path()
        {
            return Some(trace);
        }
        let mut solver = cadical::CaDiCaL::new();
        ts.load_init(&mut solver);
        let mut unroll = TransysUnroll::new(ts);
        let mut sparse = Vec::new();
        if inputs.len() > 4 * n {
            // Bias wide input vectors toward small integers. Do not restrict
            // any bit that directly selects the next value of a latch.
            sparse.extend(
                ts.input()
                    .enumerate()
                    .filter_map(|(i, v)| (i % 32 < 28 && !driven.contains(&v)).then_some(!v.lit())),
            );
        }
        for k in 0..=depth {
            if self.is_interrupted() {
                break;
            }
            unroll.unroll_to(k);
            for &l in &sparse {
                solver.add_clause(&[unroll.lit_next(l, k)]);
            }
            unroll.load_trans(&mut solver, k, true);
            if k < 4 {
                continue;
            }
            let bad = unroll.lit_next(ts.bad[0], k);
            if solver.solve_limited(&[bad], 5000) == Some(true) {
                let trace = unroll.cex(&solver);
                return (trace.replay_complete(ts, true) == Some(0)).then_some(trace);
            }
        }
        None
    }
}

// Internal signals can enlarge a deep unrolling substantially. Reuse
// the cone saved before introducing internal signals, then try an unrestricted input sequence
// several frames past the current frontier. Skip inconclusive queries.
impl IC3 {
    // When each frame has thousands of independent inputs, a short
    // unrestricted path can be cheaper than lifting the first few cubes.
    pub(super) fn probe_wide_inputs(&self) -> Option<BlCex> {
        let ts = &self.ts;
        if !self.cfg.adaptive
            || self.cfg.inn
            || ts.constraint.is_empty()
            || ts.input.len() < 4096
            || ts.latch.len() < 8192
            || ts.input.len() * 4 < ts.latch.len()
            || ts.rel.num_var() > 100_000
            || self.ots.init.values().any(|l| l.try_constant().is_none())
            || self.is_interrupted()
        {
            return None;
        }
        self.search_temporal_cone(8)
    }

    // Walk backwards from the property at the requested depth. A register
    // encountered at k only needs its driver at k-1. Constraints are roots
    // at every step, even when independent of the property.
    fn search_temporal_cone(&self, depth: usize) -> Option<BlCex> {
        self.search_ordered_cone(depth, ConeOrder::Backward)
    }

    fn search_ordered_cone(&self, depth: usize, order: ConeOrder) -> Option<BlCex> {
        let ts = &*self.ts;
        if ts.init.values().any(|l| l.try_constant().is_none()) {
            return None;
        }
        let mut unroll = TransysUnroll::new(ts);
        unroll.unroll_to(depth);
        let mut solver = kissat::Kissat::new();
        ts.load_init(&mut solver);
        Self::load_temporal_cone(&unroll, &mut solver, order, || self.is_interrupted())?;
        if !solver.solve_bounded(100_000, || self.is_interrupted())? {
            return None;
        }
        let trace = self.rst.restore_cex(&unroll.cex(&solver));
        drop(solver);
        self.replay_cone(&trace)
    }

    // The caller chooses whether to restrict the starting state. A
    // satisfying assignment may omit logic outside the cone, but UNSAT
    // excludes every complete transition sequence at this depth.
    pub(super) fn load_temporal_cone(
        unroll: &TransysUnroll<Transys>,
        solver: &mut kissat::Kissat,
        order: ConeOrder,
        stop: impl Fn() -> bool,
    ) -> Option<()> {
        let ts = &**unroll;
        let depth = unroll.num_unroll;
        solver.new_var_to(unroll.max_var);
        solver.add_clause(&[logicrs::Lit::TRUE]);
        const NEGATIVE: u8 = 1;
        const POSITIVE: u8 = 2;
        const BOTH: u8 = NEGATIVE | POSITIVE;
        let mut needed = vec![ts.bad[0]];
        let mut clause = Vec::new();
        let mut load = |solver: &mut kissat::Kissat, v: Var, k, mask: u8| {
            for c in &ts.rel[v] {
                // For a positive demand on v only implications from v
                // to its definition are needed. Dual for negative demand.
                // A shared gate demanded both ways keeps both directions.
                if mask != BOTH && c.contains(&v.lit().not_if(mask == NEGATIVE)) {
                    continue;
                }
                clause.clear();
                clause.extend(c.iter().map(|&x| unroll.lit_next(x, k)));
                solver.add_clause(&clause);
            }
        };
        // The forward trace search replays the input assignment on the
        // original circuit. Store a two-bit polarity mask per gate and
        // time step, then emit clauses in the same order as before.
        let mut layers = Vec::new();
        let mut seen = vec![0u8; ts.rel.num_var()];
        for k in (0..=depth).rev() {
            if stop() {
                return None;
            }
            for l in ts.constraint() {
                needed.push(l);
                solver.add_clause(&[unroll.lit_next(l, k)]);
            }
            if k == depth {
                solver.add_clause(&[unroll.lit_next(ts.bad[0], k)]);
            }
            let mut prev = vec![];
            while let Some(lit) = needed.pop() {
                let v = lit.var();
                let mask = match order {
                    ConeOrder::Backward => BOTH,
                    ConeOrder::ForwardPolarized => {
                        if lit.polarity() {
                            POSITIVE
                        } else {
                            NEGATIVE
                        }
                    }
                };
                let used = &mut seen[usize::from(v)];
                if *used & mask != 0 {
                    continue;
                }
                *used |= mask;
                if let Some(n) = ts.next.get(&v) {
                    if k > 0 {
                        prev.push(n.not_if(!lit.polarity()));
                    }
                    continue;
                }
                match order {
                    ConeOrder::Backward => {
                        needed.extend(ts.rel.dep(v).iter().map(|d| d.lit()));
                        load(solver, v, k, BOTH);
                    }
                    ConeOrder::ForwardPolarized => {
                        // Propagate the signed demand through only the
                        // clauses needed for this direction of the gate.
                        for c in &ts.rel[v] {
                            if !c.contains(&lit) {
                                needed.extend(c.iter().copied().filter(|l| l.var() != v));
                            }
                        }
                    }
                }
            }
            if matches!(order, ConeOrder::ForwardPolarized) {
                // Paired trace probes cap the product of depth and gate
                // count. Dense masks also give us sorted gate IDs for free.
                layers.push(seen);
                seen = vec![0; ts.rel.num_var()];
            } else {
                seen.fill(0);
            }
            needed = prev;
        }
        for (k, layer) in layers.into_iter().rev().enumerate() {
            if stop() {
                return None;
            }
            for (i, mask) in layer.into_iter().enumerate() {
                let v = Var::new(i);
                if mask != 0 && !ts.is_latch(v) {
                    load(solver, v, k, mask);
                }
            }
        }
        Some(())
    }

    // Deep pipelines can advance dozens of frames before the first
    // difficult block. Only unroll a large cone after a long safe prefix.
    pub(super) fn probe_pipeline(&self, depth: usize) -> Option<BlCex> {
        if depth != 32
            || !self.cfg.adaptive
            || self.cfg.inn
            || self.ts.constraint.is_empty()
            || self.ts.latch.len() < 8192
            || self.ts.input.len() * 4 >= self.ts.latch.len()
            || self.ots.init.values().any(|l| l.try_constant().is_none())
            || self.is_interrupted()
        {
            return None;
        }
        let target = depth + depth / 4 + 1;
        if self.ts.rel.num_var() > 4_000_000 / (target + 1) {
            return None;
        }
        if let Some(trace) = refine::search(&self.ts, target, || self.is_interrupted())
            && let Some(path) = self.replay_cone(&self.rst.restore_cex(&trace))
        {
            log::info!("IC3 replayed a pipeline trace after refining gate definitions");
            return Some(path);
        }
        if self.is_interrupted() {
            return None;
        }
        self.search_cone((*self.ts).clone(), target, None)
    }

    pub(super) fn wide_lookahead(&self, ts: Transys, depth: usize) -> Option<BlCex> {
        use rand::{RngExt, SeedableRng, rngs::StdRng};
        self.search_cone(
            ts,
            depth,
            Some(StdRng::seed_from_u64(self.cfg.rseed).random()),
        )
    }

    fn search_cone(&self, ts: Transys, depth: usize, seed: Option<u64>) -> Option<BlCex> {
        let mut ts = ts.remove_dep();
        ts.assert_constraint();
        let mut unroll = TransysUnroll::new(&ts);
        let mut solver = kissat::Kissat::new();
        if let Some(seed) = seed {
            solver.set_seed(seed);
        }
        ts.load_init(&mut solver);
        unroll.unroll_to(depth);
        for k in 0..=depth {
            if self.is_interrupted() {
                return None;
            }
            unroll.load_trans(&mut solver, k, true);
        }
        solver.add_clause(&[unroll.lit_next(ts.bad[0], depth)]);
        if !solver.solve_bounded(100_000, || self.is_interrupted())? {
            return None;
        }
        let trace = self.rst.restore_cex(&unroll.cex(&solver));
        drop(solver);
        self.replay_cone(&trace)
    }

    fn replay_cone(&self, trace: &BlCex) -> Option<BlCex> {
        use super::sim::Simulation;
        // Restoring the cone omits irrelevant inputs and initial latches.
        // Fill them and simulate forward, checking the original constraints.
        let mut bits = vec![0; self.ots.rel.num_var()];
        for l in trace.state[0].iter() {
            bits[usize::from(l.var())] = u64::from(l.polarity());
        }
        let initial: Vec<_> = self
            .ots
            .latch()
            .map(|v| {
                let x = bits[usize::from(v)];
                match self.ots.init(v) {
                    Some(l) => Some(u64::from(l.try_constant()?)),
                    None => Some(x),
                }
            })
            .collect::<Option<_>>()?;
        let mut inputs = vec![];
        for frame in trace.input.iter() {
            for l in frame.iter() {
                bits[usize::from(l.var())] = u64::from(l.polarity());
            }
            inputs.push(self.ots.input().map(|v| bits[usize::from(v)]).collect());
        }
        Simulation::new(&self.ots).replay(&initial, &inputs, 1)
    }
}

#[cfg(test)]
#[test]
fn wide_probe_replays_a_trace_with_omitted_latches() {
    use logicrs::{Lit, VarSymbols};
    let mut ts = Transys::new();
    let x = ts.new_var();
    let y = ts.new_var();
    let unused = ts.new_var();
    ts.add_latch(x, Some(Lit::FALSE), !x.lit());
    ts.add_latch(y, Some(Lit::FALSE), x.lit());
    ts.add_latch(unused, Some(Lit::TRUE), unused.lit());
    ts.bad.push(y.lit());
    let solver = IC3::new(IC3Config::default(), ts, VarSymbols::default());
    assert!(solver.wide_lookahead((*solver.ts).clone(), 1).is_none());
    assert!(solver.search_temporal_cone(1).is_none());
    let trace = solver.search_temporal_cone(2).unwrap();
    assert_eq!(trace.replay_complete(&solver.ots, true), Some(0));
    let path = solver.wide_lookahead((*solver.ts).clone(), 2).unwrap();
    assert_eq!(path.len(), 3);
    assert_eq!(path.replay_complete(&solver.ots, true), Some(0));
}

#[cfg(test)]
#[test]
fn temporal_cone_checks_inputs_at_each_step() {
    use logicrs::{Lit, VarSymbols};
    let mut ts = Transys::new();
    let x = ts.new_var();
    let y = ts.new_var();
    let i = ts.new_var();
    ts.add_input(i);
    ts.add_latch(x, Some(Lit::FALSE), !x.lit());
    ts.add_latch(y, Some(Lit::FALSE), i.lit());
    ts.constraint.push(i.lit());
    ts.bad.push(ts.rel.new_and([x.lit(), y.lit()]));
    let solver = IC3::new(IC3Config::default(), ts, VarSymbols::default());
    let path = solver.search_temporal_cone(1).unwrap();
    assert_eq!(path.replay_complete(&solver.ots, true), Some(0));
    assert!(solver.search_temporal_cone(2).is_none());
}

#[cfg(test)]
#[test]
fn forward_cone_loads_constraints_outside_the_target_frame() {
    use logicrs::Lit;
    let mut ts = Transys::new();
    let i = ts.new_var();
    let x = ts.new_var();
    let y = ts.new_var();
    ts.add_input(i);
    ts.add_latch(x, Some(Lit::FALSE), i.lit());
    ts.add_latch(y, Some(Lit::FALSE), x.lit());
    ts.bad.push(y.lit());
    for constrained in [false, true] {
        if constrained {
            ts.constraint.push(!i.lit());
        }
        let mut u = TransysUnroll::new(&ts);
        u.unroll_to(2);
        for order in [ConeOrder::ForwardPolarized, ConeOrder::Backward] {
            let mut solver = kissat::Kissat::new();
            ts.load_init(&mut solver);
            IC3::load_temporal_cone(&u, &mut solver, order, || false).unwrap();
            assert_eq!(solver.solve_bounded(100, || false), Some(!constrained));
        }
    }
}

#[cfg(test)]
#[test]
fn polarized_cone_tracks_shared_gates_and_inverted_latch_edges() {
    use logicrs::Lit;
    for negated in [false, true] {
        let mut ts = Transys::new();
        let a = ts.new_var();
        let b = ts.new_var();
        let x = ts.new_var();
        ts.add_input(a);
        ts.add_input(b);
        let gate = ts.rel.new_and([a.lit(), !b.lit()]);
        ts.add_latch(x, Some(Lit::FALSE), !gate);
        // A positive occurrence in the constraint and both polarities
        // in the comparison. At time zero the latch edge inverts demand.
        ts.constraint.push(ts.rel.new_or([gate, b.lit()]));
        ts.bad.push(ts.rel.new_xnor(x.lit(), gate).not_if(negated));
        let mut u = TransysUnroll::new(&ts);
        u.unroll_to(1);
        for assignment in 0usize..16 {
            let mut solver = kissat::Kissat::new();
            ts.load_init(&mut solver);
            let bit = |n: usize| assignment & (1usize << n) != 0;
            for k in 0..=1 {
                for (index, input) in [a, b].into_iter().enumerate() {
                    let value = bit(2 * k + index);
                    solver.add_clause(&[u.lit_next(input.lit().not_if(!value), k)]);
                }
            }
            IC3::load_temporal_cone(&u, &mut solver, ConeOrder::ForwardPolarized, || false)
                .unwrap();
            let g0 = bit(0) && !bit(1);
            let g1 = bit(2) && !bit(3);
            let expected = (g0 || bit(1)) && (g1 || bit(3)) && ((g0 != g1) ^ negated);
            assert_eq!(
                solver.solve_bounded(100, || false),
                Some(expected),
                "assignment={assignment} negated={negated}"
            );
        }
    }
}

#[test]
fn allocate_unrolling_only_for_refinement_or_scheduled_lookahead() {
    use logicrs::Lit;
    let mut ts = Transys::new();
    let i = ts.new_var();
    ts.add_input(i);
    ts.constraint.push(i.lit());
    for _ in 0..32 {
        let v = ts.new_var();
        ts.add_latch(v, Some(Lit::FALSE), v.lit());
    }
    ts.bad.push(ts.latch[0].lit());
    let mut cfg = IC3Config::default();
    assert!(LocalAbs::new(&ts, &cfg).bounded.is_some());
    cfg.inn = true;
    let independent = LocalAbs::new(&ts, &cfg);
    assert!(independent.probe_small && independent.bounded.is_none());
    cfg.inn = false;
    cfg.adaptive = false;
    let concrete = LocalAbs::new(&ts, &cfg);
    assert!(concrete.bounded.is_none());
    assert!(concrete.refine_has(i) && concrete.refine_has(ts.latch[1]));
    cfg.abs_cst = true;
    assert!(LocalAbs::new(&ts, &cfg).bounded.is_some());
    cfg.abs_cst = false;
    cfg.abs_trans = true;
    assert!(LocalAbs::new(&ts, &cfg).bounded.is_some());
}
