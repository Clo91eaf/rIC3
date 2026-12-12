use super::IC3;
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

pub struct LocalAbs {
    refine: GHashSet<Var>,
    uts: TransysUnroll<Transys>,
    solver: cadical::CaDiCaL,
    probe_at: usize,
    kslv: usize,
    opt: GHashMap<Var, Var>,
    opt_rev: GHashMap<Var, Var>,
    foundcex: bool,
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
        let opt = uts.opt.clone();
        let opt_rev: GHashMap<Var, Var> = opt.iter().map(|(k, v)| (*v, *k)).collect();
        for r in refine.iter() {
            if let Some(o) = opt.get(r) {
                solver.add_clause(&[o.lit()]);
            }
        }
        Self {
            refine,
            uts,
            solver,
            kslv: 0,
            probe_at: if !cfg.adaptive
                || cfg.inn
                || cfg.abs_cst
                || cfg.abs_trans
                || ts.constraint.is_empty()
                || ts.constraint.len() * 16 > ts.latch.len()
            {
                usize::MAX
            } else {
                PROBE_INTERVAL
            },
            opt,
            opt_rev,
            foundcex: false,
        }
    }

    pub fn cex(&self) -> Option<BlCex> {
        if !self.foundcex {
            return None;
        }
        Some(self.uts.cex(&self.solver))
    }

    #[inline]
    pub fn refine_has(&self, x: Var) -> bool {
        self.refine.contains(&x)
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
    pub(super) fn probe_cex(&mut self) -> Option<usize> {
        if self.statistic.num_mic < self.localabs.probe_at {
            return None;
        }
        let level = self.level();
        let abs = &mut self.localabs;
        let depth = (abs.kslv * 2).max(FIRST_DEPTH);
        abs.probe_at = usize::MAX;
        // Keep shallow probes even if IC3 advances quickly. Deeper probes
        // are useful mainly when blocking stalls near the initial states.
        if (depth > 2 * FIRST_DEPTH && level > FIRST_DEPTH)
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
            abs.foundcex = true;
            return Some(depth);
        }
        abs.probe_at = self.statistic.num_mic + PROBE_INTERVAL;
        None
    }

    pub(super) fn check_cex_by_bmc(&mut self, depth: usize) -> Option<bool> {
        debug!("localabs: checking cex by bmc with depth {depth}");
        if self.cfg.adaptive
            && (depth > 64
                || self.ts.rel.num_var() > MAX_VARS / (depth + 1)
                || depth < self.localabs.kslv)
        {
            return None;
        }
        self.localabs.uts.unroll_to(depth);
        for k in self.localabs.kslv + 1..=depth {
            self.localabs
                .uts
                .load_trans(&mut self.localabs.solver, k, !self.cfg.abs_cst);
        }
        self.localabs.kslv = depth;
        let mut assump = LitVec::new();
        for (k, v) in self.localabs.opt.iter() {
            if !self.localabs.refine.contains(k) {
                assump.push(v.lit());
            }
        }
        assump.shuffle(&mut self.rng);
        match self.localabs.check(assump, self.cfg.adaptive) {
            Refinement::Concrete => None,
            Refinement::Core(assump) => {
                for l in assump {
                    let ln = self.localabs.opt_rev[&l.var()];
                    assert!(!self.localabs.refine.contains(&ln));
                    self.localabs.refine.insert(ln);
                    self.localabs.solver.add_clause(&[l]);
                }
                info!("localabs: refine size: {}", self.localabs.refine.len());
                Some(false)
            }
            Refinement::Witness => {
                info!("localabs: cex checking passed");
                self.localabs.foundcex = true;
                Some(true)
            }
        }
    }
}
