//! Learn an invariant for alternate states, then check it on the original
//! system. In particular an error on the first transition need not have a
//! legal continuation. A proof of the paired system alone is insufficient.

use super::{Evidence, IC3, IC3Config};
use crate::{
    Engine, McResult,
    transys::{Transys, TransysIf, certify::Restore, unroll::TransysUnroll},
};
use cadical::CaDiCaL;
use logicrs::{Lit, LitVec, LitVvec, Var, VarLMap, VarSymbols, VarVMap, satif::Satif};

mod fifo;
pub(super) mod prefix;
pub(super) mod symbolic;

#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub(super) enum Schedule {
    #[default]
    Disabled,
    BeforeBlocking,
    AtStall,
}

impl Schedule {
    pub(super) fn for_system(self, ts: &Transys) -> Self {
        if self != Self::Disabled
            && ts.latch.len() >= 4096
            && !ts.constraint.is_empty()
            && ts.rel.num_var() <= 300_000
            && ts.init.values().all(|l| l.try_constant().is_some())
        {
            self
        } else {
            Self::Disabled
        }
    }
}

fn idx(l: Lit) -> usize {
    usize::from(l.var())
}

// The phase literal is true initially and flips unconditionally. Require
// a constraint linking it to an input before attempting the larger search.
fn phase(ts: &Transys) -> Option<Lit> {
    for v in ts.latch() {
        if ts.next(v.lit()) != !v.lit() {
            continue;
        }
        let Some(b) = ts.init(v).and_then(|l| l.try_constant()) else {
            continue;
        };
        if ts.constraint().any(|c| {
            let deps = ts.rel.dep(c.var());
            deps.len() == 2 && deps.contains(&v) && deps.iter().any(|d| ts.input.contains(d))
        }) {
            return Some(v.lit().not_if(!b));
        }
    }
    None
}

fn paired(ts: &Transys, phase: Lit) -> Option<(Transys, VarLMap)> {
    let mut u = TransysUnroll::new(ts);
    u.unroll_to(1);
    let mut w = u.compile();
    w.bad[0] = w.rel.new_or([ts.bad[0], w.bad[0]]);
    // Propagate the fixed phase through the constraints to specialize
    // both clock inputs before variable elimination.
    let mut values = vec![None; w.rel.num_var()];
    values[0] = Some(Lit::TRUE.polarity());
    values[idx(phase)] = Some(phase.polarity());
    for c in w.constraint() {
        values[idx(c)] = Some(c.polarity());
    }
    // Follow both sets of constraints after substituting latch drivers.
    // A second-phase constraint may force a first-phase input. Keep the
    // original gate order and leave the full relation for the search.
    let mut cone: Vec<_> = w
        .rel
        .fanins(w.constraint().map(|l| l.var()))
        .into_iter()
        .collect();
    cone.sort_unstable();
    for _ in 0..8 {
        let mut changed = false;
        'clause: for c in cone.iter().flat_map(|&v| &w.rel[v]) {
            let mut unit = None;
            for &l in c.iter() {
                match values[idx(l)] {
                    Some(b) if b == l.polarity() => continue 'clause,
                    None if unit.replace(l).is_some() => continue 'clause,
                    _ => (),
                }
            }
            let l = unit?;
            values[idx(l)] = Some(l.polarity());
            changed = true;
        }
        if !changed {
            break;
        }
    }
    let mut map = VarLMap::new();
    for v in w.input() {
        if let Some(b) = values[usize::from(v)] {
            map.insert(v, Lit::constant(b));
        }
    }
    if map.is_empty() {
        return None;
    }
    w.init.remove(&phase.var());
    map.insert(phase.var(), Lit::constant(phase.polarity()));
    let mut restore = Restore::new(&w);
    w.replace(&map, &mut restore);
    Some((w, map))
}

// Specialize the inputs with both phases before relaxing the system.
// A two-step constraint can pull a whole data bus into every lifted
// predecessor, even for an unrelated control bit. When a minority of
// second-step cones are large, keep just the small second-step cones.
// They can still refer to both halves of the cycle. Both replay and
// induction check the result against the original constraints.
fn project_constraints(w: &mut Transys, per_step: usize) -> bool {
    if per_step == 0 || w.constraint.len() != 2 * per_step {
        return false;
    }
    let mut kept = LitVec::new();
    for &c in &w.constraint[per_step..] {
        if w.rel.fanins([c.var()].into_iter()).len() <= 64 {
            kept.push(c);
        }
    }
    if kept.len() == per_step || kept.len() * 2 <= per_step {
        return false;
    }
    w.constraint = kept;
    true
}

// Given two time steps per SAT frame, restore the original inputs with
// their phase-specific constant values. An omitted latch or input is a
// guess until the entire path has replayed on the original system.
fn replay_pairs(ts: &Transys, fixed: &VarLMap, trace: &crate::BlCex) -> Option<crate::BlCex> {
    let mut u = TransysUnroll::new(ts);
    u.unroll_to(1);
    let mut bits = vec![0; usize::from(u.max_var) + 1];
    for &l in trace.state.first()?.iter() {
        bits[idx(l)] = u64::from(l.polarity());
    }
    let initial = ts
        .latch()
        .map(|v| match ts.init(v) {
            Some(l) => l.try_constant().map(u64::from),
            None => Some(bits[usize::from(v)]),
        })
        .collect::<Option<Vec<_>>>()?;
    let mut inputs = vec![];
    for frame in &trace.input {
        for &l in frame.iter() {
            bits[idx(l)] = u64::from(l.polarity());
        }
        for k in 0..=1 {
            let word = ts
                .input()
                .map(|v| {
                    let l = u.lit_next(v.lit(), k);
                    let x = fixed
                        .get(&l.var())
                        .and_then(|b| b.try_constant())
                        .map(u64::from)
                        .unwrap_or(bits[idx(l)]);
                    x ^ u64::from(!l.polarity())
                })
                .collect();
            inputs.push(word);
        }
    }
    super::sim::Simulation::new(ts).replay(&initial, &inputs, 1)
}

fn paired_trace(
    ts: &Transys,
    w: &Transys,
    fixed: &VarLMap,
    depth: usize,
    stop: impl Fn() -> bool,
) -> Option<crate::BlCex> {
    let mut pre = crate::config::PreprocConfig::default();
    pre.scorr = false;
    pre.frts = false;
    let (reduced, restore) = w.clone().preproc(&pre, Restore::new(w));
    if reduced.rel.num_var() > 1_500_000 / (depth + 1)
        || reduced.init.values().any(|l| l.try_constant().is_none())
        || stop()
    {
        return None;
    }
    let mut u = TransysUnroll::new(&reduced);
    u.unroll_to(depth);
    let mut solver = kissat::Kissat::new();
    reduced.load_init(&mut solver);
    IC3::load_temporal_cone(
        &u,
        &mut solver,
        super::localabs::ConeOrder::ForwardPolarized,
        &stop,
    )?;
    if !solver.solve_bounded(200_000, &stop)? {
        return None;
    }
    let trace = restore.restore_cex(&u.cex(&solver));
    drop(solver);
    replay_pairs(ts, fixed, &trace)
}

// A signal can become state-only after substituting the clock inputs.
// Copy its specialized definition, never the original gate at that index.
// Only leaves that denote real registers or constants may survive.
fn state_predicates(ts: &Transys, paired: &Transys, cubes: &mut [LitVec]) -> Option<Transys> {
    let mut map = VarVMap::new_self_map(Var::CONST);
    for v in ts.latch() {
        map.insert(v, v);
    }
    let roots = cubes.iter().flat_map(|q| q.iter().map(|l| l.var()));
    for v in paired.rel.fanins(roots) {
        if paired.rel.is_leaf(v) && map.get(&v).is_none() {
            return None;
        }
    }
    let mut extended = ts.clone();
    for q in cubes {
        for l in q.iter_mut() {
            extended.rel.migrate(&paired.rel, l.var(), &mut map);
            *l = map.lit_map(*l)?;
        }
    }
    Some(extended)
}

// Keep the order of SAT assumptions and certificate literals stable for
// both representations. A predicate is required, a cube is forbidden.
enum PhaseInvariant {
    Predicate(Lit),
    Cubes(Vec<LitVec>),
}

impl PhaseInvariant {
    // Every projection must discharge the same obligations on the original
    // relation. Extra gates only define state predicates. The phase guards
    // the exported invariant, never the safety property.
    fn certify(
        self,
        original: &Transys,
        extended: Option<Transys>,
        phase: Lit,
        stop: impl Fn() -> bool,
    ) -> Option<Evidence> {
        let ts = extended.as_ref().unwrap_or(original);
        let cubes = match self {
            Self::Predicate(pred) => {
                validate(ts, &[LitVec::from(!phase), LitVec::from(!pred)], stop)?;
                LitVvec::from_iter([LitVec::from_iter([phase, !pred])])
            }
            Self::Cubes(mut cubes) => {
                cubes.push(LitVec::from(!phase));
                validate(ts, &cubes, stop)?;
                cubes.pop();
                for cube in &mut cubes {
                    cube.push(phase);
                }
                LitVvec::from_iter(cubes)
            }
        };
        Some(Evidence::Induction {
            depth: 2,
            cubes,
            extended: extended.map(Box::new),
        })
    }
}

// A cube is forbidden at every even state. Check initial exclusion,
// safety of both steps, and closure for each forbidden cube. Variables
// in the SAT instance are allocated only for the cones being checked.
fn validate(ts: &Transys, cubes: &[LitVec], stop: impl Fn() -> bool) -> Option<()> {
    let mut latch = vec![false; ts.rel.num_var()];
    for v in ts.latch() {
        latch[usize::from(v)] = true;
    }
    let mut support = Vec::new();
    let mut gates = Vec::new();
    for q in cubes {
        for &l in q.iter() {
            if latch[idx(l)] {
                support.push(l.var());
            } else {
                gates.push(l.var());
            }
        }
    }
    if !gates.is_empty() {
        // Check initial exclusion without assuming any environment input.
        let cone = ts.rel.fanins(gates.drain(..));
        let mut initial = CaDiCaL::new();
        initial.new_var_to(ts.max_var());
        initial.add_clause(&[Lit::TRUE]);
        for v in cone {
            if latch[usize::from(v)] {
                support.push(v);
            } else if !v.is_constant() {
                if ts.rel.is_leaf(v) {
                    return None;
                }
                gates.push(v);
                for c in &ts.rel[v] {
                    initial.add_clause(c);
                }
            }
        }
        for v in ts.latch() {
            if let Some(l) = ts.init(v) {
                initial.add_clause(&[v.lit().not_if(!l.try_constant()?)]);
            }
        }
        for q in cubes {
            if stop() || initial.solve_limited(q, 100_000)? {
                return None;
            }
        }
    } else if cubes.iter().any(|q| {
        !q.iter()
            .any(|l| ts.init(l.var()) == Some(Lit::constant(!l.polarity())))
    }) {
        return None;
    }
    let mut u = TransysUnroll::new(ts);
    u.unroll_to(2);
    let mut solver = CaDiCaL::new();
    let mut seen = vec![false; ts.rel.num_var() * 2];
    let mut map = vec![None; usize::from(u.max_var) + 1];
    let mut remap = |l: Lit, s: &mut CaDiCaL| {
        map[idx(l)]
            .get_or_insert_with(|| s.new_var().lit())
            .not_if(!l.polarity())
    };
    solver.new_var_to(Var::CONST);
    let constant = remap(Lit::TRUE, &mut solver);
    solver.add_clause(&[constant]);
    let mut clause = Vec::new();
    for q in cubes {
        clause.clear();
        clause.extend(q.iter().map(|l| remap(!*l, &mut solver)));
        solver.add_clause(&clause);
    }
    // Ground every derived predicate in the starting and ending registers.
    for v in gates {
        for c in &ts.rel[v] {
            for k in [0, 2] {
                clause.clear();
                clause.extend(c.iter().map(|&x| remap(u.lit_next(x, k), &mut solver)));
                solver.add_clause(&clause);
            }
        }
    }
    let mut stack = vec![];
    for k in 0..2 {
        for l in ts.constraint() {
            let v = remap(u.lit_next(l, k), &mut solver);
            solver.add_clause(&[v]);
            stack.push((k, l.var()));
        }
        stack.push((k, ts.bad[0].var()));
        if k == 1 {
            stack.extend(support.iter().map(|&v| (k, ts.next(v.lit()).var())));
        }
        while let Some((n, v)) = stack.pop() {
            if std::mem::replace(&mut seen[ts.rel.num_var() * n + usize::from(v)], true) {
                continue;
            }
            if n > 0 && latch[usize::from(v)] {
                stack.push((n - 1, ts.next(v.lit()).var()));
                continue;
            }
            stack.extend(ts.rel.dep(v).iter().map(|&x| (n, x)));
            for c in &ts.rel[v] {
                clause.clear();
                clause.extend(c.iter().map(|&x| remap(u.lit_next(x, n), &mut solver)));
                solver.add_clause(&clause);
            }
        }
        let bad = remap(u.lit_next(ts.bad[0], k), &mut solver);
        if stop() || solver.solve_limited(&[bad], 100_000)? {
            return None;
        }
    }
    check_closure(&mut solver, cubes, |l, s| remap(u.lit_next(l, 2), s), stop)
}

const CLOSURE_BATCH: usize = 128;

fn check_closure(
    solver: &mut CaDiCaL,
    cubes: &[LitVec],
    mut next: impl FnMut(Lit, &mut CaDiCaL) -> Lit,
    stop: impl Fn() -> bool,
) -> Option<()> {
    let mut clause = Vec::new();
    for group in cubes.chunks(CLOSURE_BATCH) {
        if stop() {
            return None;
        }
        if cubes.len() >= 8 * CLOSURE_BATCH && group.len() > 1 {
            // Ask if any forbidden cube can occur after two steps.
            // A selected cube implies all its literals. When the group
            // is disabled, setting all selectors to false is always legal.
            clause.clear();
            for q in group {
                let selected = solver.new_var().lit();
                for &l in q.iter() {
                    let end = next(l, solver);
                    solver.add_clause(&[!selected, end]);
                }
                clause.push(selected);
            }
            let active = solver.new_var().lit();
            clause.push(!active);
            solver.add_clause(&clause);
            let result = solver.solve_limited(&[active], 200_000);
            solver.add_clause(&[!active]);
            match result {
                Some(false) => continue,
                Some(true) => return None,
                None => (), // Retry individually if the combined query was too hard.
            }
        }
        for q in group {
            clause.clear();
            clause.extend(q.iter().map(|&l| next(l, solver)));
            if stop() || solver.solve_limited(&clause, 100_000)? {
                return None;
            }
        }
    }
    Some(())
}

impl IC3 {
    // Broad obligations that resist literal deletion suggest that the
    // environment still matters. Dropping bus constraints in this case
    // can create spurious paths or many near-duplicate blocking clauses.
    fn prefer_full_pair(&self) -> bool {
        self.statistic
            .avg_po_cube_len
            .mean()
            .is_some_and(|n| n >= 128.0)
            && self.statistic.mic_drop.rate().is_some_and(|r| r < 0.25)
    }

    // When both searches generalize over internal signals, use the
    // first search as a trial of parent-guided literal deletion. Try
    // activity order alone if fewer than one in four attempts worked.
    pub(super) fn internal_parent_bias(&self) -> bool {
        !self.cfg.inn
            || self.statistic.num_mic < 128
            || self
                .statistic
                .mic_drop
                .rate()
                .is_none_or(|rate| rate >= 0.25)
    }

    pub(super) fn paired_parent_bias(&self) -> bool {
        let Some((budget, super::Retry::InternalThenScorr)) = self.retry else {
            return true;
        };
        if self.frame.len() < 3 {
            return true;
        }
        let previous = self.frame.len() - 2;
        let earlier: usize = (1..=previous).map(|i| self.frame[i].len()).sum();
        let frontier = self.frame.last().len();
        // After exhausting the first budget, diversify if most learned
        // clauses are stuck at the frontier. On an early handoff, check
        // whether enough clauses have reached it to guide deletion.
        if self.statistic.num_mic >= budget {
            frontier <= earlier
        } else if self.level() >= 8
            && self.ots.input.len() < 1024
            && self.statistic.num_down == self.down_at_extend
        {
            frontier * previous >= earlier
        } else {
            true
        }
    }

    pub(super) fn clock_due(&mut self) -> bool {
        if self.clock_search != Schedule::AtStall {
            return false;
        }
        if self.wide_probe.is_some() {
            // Waiting for level 16 can consume the entire budget. If a
            // clock is available the paired solver can run the probe itself.
            if !self.cfg.inn || self.level() < 8 || self.statistic.num_mic < 128 {
                return false;
            }
            if phase(&self.ots).is_none() {
                self.clock_search = Schedule::Disabled;
                return false;
            }
            return true;
        }
        // A wide input bus can make even a shallow frame expensive. If
        // generalization stalls there, try the clock pair before spending
        // the entire first budget. Keep cheap pipeline prefixes running.
        let wide = self.ots.input.len() >= 1024;
        // Give short proofs over internal signals the full budget.
        // On narrow buses, try pairing after 128 cubes in a deep prefix.
        // Wide buses use their own handoff thresholds below.
        (self.cfg.inn
            && (self.statistic.num_mic >= 512
                || (!wide && self.level() >= 8 && self.statistic.num_mic >= 128)))
            || (matches!(self.retry, Some((_, super::Retry::InternalThenScorr)))
                && ((self.statistic.num_mic >= 256 && (wide || self.level() >= 12))
                    // If the prefix already took many generalizations,
                    // switch at a fresh frame. Switching in the middle of
                    // a burst can change which parent lemmas we prefer.
                    || (!wide
                        && self.level() >= 8
                        && self.statistic.num_mic >= 128
                        && self.statistic.num_down == self.down_at_extend)
                    || (wide && self.statistic.num_mic >= 192 && self.level() >= 8)))
    }

    // Try building the phase predicate directly before invoking nested IC3.
    pub(super) fn clock_projection(&self) -> Option<Evidence> {
        let ts = &self.ots;
        if self.clock_search == Schedule::Disabled
            || !self.cfg.adaptive
            || ts.bad.len() != 1
            || self.is_interrupted()
        {
            return None;
        }
        let phase = phase(ts)?;
        let stop = || self.is_interrupted();
        if let Some((extended, pred, size, kind)) = fifo::project_queue(self)
            && let Some(proof) =
                PhaseInvariant::Predicate(pred).certify(ts, Some(extended), phase, stop)
        {
            log::info!("IC3 verified a two-step queue invariant over {size} {kind}");
            return Some(proof);
        }
        if ts.input.len() * 32 >= ts.latch.len() || stop() {
            return None;
        }
        let (extended, pred) = symbolic::project_constants(ts, stop)?;
        let proof = PhaseInvariant::Predicate(pred).certify(ts, Some(extended), phase, stop)?;
        log::info!("IC3 proved safety using constants preserved across a clock pair");
        Some(proof)
    }

    pub(super) fn try_clock(&mut self) -> Option<Evidence> {
        if std::mem::take(&mut self.clock_search) == Schedule::Disabled {
            return None;
        }
        self.check_clock(true)
    }

    fn check_clock(&self, allow_projection: bool) -> Option<Evidence> {
        if self.is_interrupted() {
            return None;
        }
        let ts = &self.ots;
        let phase = phase(ts)?;
        let (mut w, fixed) = paired(ts, phase)?;
        if self.cfg.adaptive
            && !self.cfg.inn
            && self.level() >= 8
            && ts.input.len() >= 1024
            && let Some(trace) = paired_trace(ts, &w, &fixed, 15, || self.is_interrupted())
        {
            let depth = trace.len() - 1;
            log::info!("IC3 replayed a paired clock path at depth {depth}");
            return Some(Evidence::Trace(trace));
        }
        let mut cfg = IC3Config::default();
        cfg.adaptive = false;
        cfg.preproc.scorr = false;
        cfg.preproc.frts = false;
        // Try a different generalization policy after a stalled search.
        // Fixing the clock can turn shared input logic into state-only
        // signals. On large arrays and wide buses learn directly over them.
        let wide = ts.input.len() >= 1024;
        let internal = wide || (ts.latch.len() >= 65536 && ts.input.len() * 32 < ts.latch.len());
        let diversify = self.cfg.adaptive && !internal;
        let projected = allow_projection
            && !internal
            && ts.input.len() * 32 >= ts.latch.len()
            && !self.prefer_full_pair()
            && project_constraints(&mut w, ts.constraint.len());
        if projected {
            log::info!(
                "IC3 kept {} of {} clock constraints for paired search",
                w.constraint.len(),
                ts.constraint.len() * 2
            );
        }
        cfg.inn = internal;
        if internal {
            cfg.parent_lemma = self.internal_parent_bias();
        }
        cfg.ctg = !internal;
        cfg.dynamic = !diversify && !internal;
        cfg.mab = diversify;
        cfg.drop_po = internal;
        cfg.rseed = self.cfg.rseed;
        cfg.time_limit = Some(self.cfg.time_limit.map_or(90, |t| {
            t.saturating_sub(self.statistic.time.time().as_secs())
                .min(90)
        }));
        let mut inner = Self::new(cfg, w, VarSymbols::default());
        inner.paired_internal = internal;
        // On wide input buses, keeping even a few extra literals can
        // delay convergence. Retain the usual deletion policy there.
        inner.keep_repeated_cores = !wide;
        if diversify {
            // When the reduced pair still needs independent inputs from
            // both phases, try two shallow predecessor exclusions per literal.
            if inner.ts.input.len() > ts.input.len() {
                inner.cfg.mab = false;
                inner.cfg.ctg_max = 2;
                inner.cfg.ctg_limit = 2;
            } else {
                // The projected predecessor may have lost many literals
                // from the parent. Prefer retaining the shared ones if
                // deletion was already successful on the original frames.
                inner.cfg.parent_lemma = self.paired_parent_bias()
                    || (projected && self.statistic.mic_drop.rate().is_some_and(|r| r >= 0.25));
            }
            inner.inf_solver.dcs.keep_binary_order = true;
            inner.lift.keep_binary_order();
        }
        inner.set_ctrl(self.ctrl.clone());
        // Let the paired engine reuse its preprocessed system for both
        // the depth-25 lookahead and the proof search on a miss.
        inner.localabs.probe_pair = self.wide_probe.is_some() && allow_projection;
        match inner.check()[0] {
            McResult::UNSAT => (),
            McResult::SAT(_) => {
                // The error may be in either half of the last pair.
                // Return the first actual violation on the original system.
                let Some(trace) = replay_pairs(ts, &fixed, &inner.cex()) else {
                    if !projected {
                        return None;
                    }
                    // A relaxed path may violate a dropped constraint.
                    // Retry once with both phases under the same deadline.
                    drop(inner);
                    log::info!("IC3 restoring both phases of the clock constraints");
                    return self.check_clock(false);
                };
                let depth = trace.len() - 1;
                if matches!(inner.evidence, Some(Evidence::Trace(_))) {
                    log::info!("IC3 replayed a paired clock path at depth {depth}");
                } else {
                    log::info!("IC3 replayed paired IC3 obligations at depth {depth}");
                }
                return Some(Evidence::Trace(trace));
            }
            McResult::Unknown(_) => return None,
        }
        let mut cubes = inner.invariant();
        let extended = if internal {
            Some(state_predicates(ts, &inner.ots, &mut cubes)?)
        } else {
            None
        };
        drop(inner);
        let count = cubes.len() + 1;
        let proof =
            PhaseInvariant::Cubes(cubes).certify(ts, extended, phase, || self.is_interrupted())?;
        log::info!("IC3 verified {count} clauses across a two-step clock cycle");
        Some(proof)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pending_wide_probe_replays_each_half_of_pair_twelve() {
        for depth in [24, 25] {
            let mut ts = Transys::new();
            let clock = ts.new_var();
            ts.add_input(clock);
            let phase = ts.new_var();
            ts.add_latch(phase, Some(Lit::FALSE), !phase.lit());
            ts.constraint
                .push(ts.rel.new_xnor(phase.lit(), clock.lit()));
            let mut delayed = Lit::TRUE;
            for _ in 0..depth {
                let bit = ts.new_var();
                ts.add_latch(bit, Some(Lit::FALSE), delayed);
                delayed = bit.lit();
            }
            ts.bad
                .push(ts.rel.new_and([delayed, clock.lit().not_if(depth == 24)]));
            let mut engine = IC3::new(IC3Config::default(), ts.clone(), VarSymbols::default());
            engine.cfg.inn = true;
            engine.clock_search = Schedule::AtStall;
            engine.wide_probe = Some(Box::new(ts.clone()));
            for _ in 0..8 {
                engine.extend();
            }
            engine.statistic.num_mic = 128;
            assert!(!engine.clock_due());
            engine.extend();
            engine.statistic.num_mic = 127;
            assert!(!engine.clock_due());
            engine.statistic.num_mic += 1;
            assert!(engine.clock_due());
            let evidence = engine.probe_blocking().unwrap();
            assert_eq!(engine.accept(evidence), McResult::SAT(depth));
            assert_eq!(engine.cex().replay_complete(&ts, true), Some(0));
            assert_eq!(engine.clock_search, Schedule::Disabled);
        }
    }

    #[test]
    fn paired_ic3_recovers_errors_in_either_half_of_a_later_pair() {
        for depth in [2, 3] {
            let mut ts = Transys::new();
            let clock = ts.new_var();
            ts.add_input(clock);
            let data = ts.new_var();
            ts.add_input(data);
            let phase = ts.new_var();
            ts.add_latch(phase, Some(Lit::FALSE), !phase.lit());
            ts.constraint
                .push(ts.rel.new_xnor(phase.lit(), clock.lit()));
            let mut bit = data.lit();
            for _ in 0..depth {
                let v = ts.new_var();
                ts.add_latch(v, Some(Lit::FALSE), bit);
                bit = v.lit();
            }
            ts.bad
                .push(ts.rel.new_and([bit, clock.lit().not_if(depth == 2)]));
            let mut engine = IC3::new(IC3Config::default(), ts.clone(), VarSymbols::default());
            engine.extend();
            engine.clock_search = Schedule::BeforeBlocking;
            let evidence = engine.try_clock().unwrap();
            assert_eq!(engine.accept(evidence), McResult::SAT(depth));
            let trace = engine.cex();
            assert_eq!(trace.len(), depth + 1);
            assert_eq!(trace.replay_complete(&ts, true), Some(0));
        }
    }

    #[test]
    fn second_phase_constraint_can_fix_a_first_phase_input() {
        let mut ts = Transys::new();
        let clock = ts.new_var();
        let data = ts.new_var();
        let phase_bit = ts.new_var();
        let delayed = ts.new_var();
        ts.add_input(clock);
        ts.add_input(data);
        ts.add_latch(phase_bit, Some(Lit::FALSE), !phase_bit.lit());
        ts.add_latch(delayed, None, !data.lit());
        ts.constraint
            .push(ts.rel.new_xnor(phase_bit.lit(), clock.lit()));
        ts.constraint
            .push(ts.rel.new_or([!phase_bit.lit(), delayed.lit()]));
        ts.bad.push(ts.rel.new_and([data.lit(), delayed.lit()]));

        let (w, fixed) = paired(&ts, phase(&ts).unwrap()).unwrap();
        let mut u = TransysUnroll::new(&ts);
        u.unroll_to(1);
        let second = u.var_next(data, 1);
        assert_eq!(fixed.get(&data), Some(&Lit::FALSE));
        assert!(fixed.get(&second).is_none());
        assert_eq!(w.input, vec![second]);
    }

    #[test]
    fn replay_expands_fixed_and_free_inputs_and_checks_both_phases() {
        let mut ts = Transys::new();
        let i = ts.new_var();
        ts.add_input(i);
        let data = ts.new_var();
        ts.add_input(data);
        let c = ts.new_var();
        ts.add_latch(c, Some(Lit::FALSE), !c.lit());
        let q = ts.new_var();
        ts.add_latch(q, Some(Lit::FALSE), data.lit());
        ts.constraint.push(ts.rel.new_xnor(c.lit(), i.lit()));
        ts.bad.push(ts.rel.new_and([q.lit(), !data.lit()]));
        let (w, fixed) = paired(&ts, phase(&ts).unwrap()).unwrap();
        let mut u = TransysUnroll::new(&ts);
        u.unroll_to(1);
        let second = u.lit_next(data.lit(), 1);
        let mut trace = crate::BlCex::new();
        trace.state = vec![LitVec::new(); 2];
        trace.input = vec![
            LitVec::from([data.lit(), !second]),
            LitVec::from([!data.lit(), !second]),
        ];
        let odd = replay_pairs(&ts, &fixed, &trace).unwrap();
        assert_eq!(odd.len(), 2);
        assert!(odd.input[0].contains(&!i.lit()));
        assert!(odd.input[1].contains(&i.lit()));
        trace.input[0] = LitVec::from([!data.lit(), second]);
        let even = replay_pairs(&ts, &fixed, &trace).unwrap();
        assert_eq!(even.len(), 3);
        assert_eq!(even.replay_complete(&ts, true), Some(0));
        assert!(replay_pairs(&ts, &VarLMap::new(), &trace).is_none());
        assert!(paired_trace(&ts, &w, &fixed, 1, || true).is_none());
        assert!(paired_trace(&ts, &w, &fixed, 1, || false).is_some());
    }

    #[test]
    fn projected_error_must_still_satisfy_the_original_bus_constraint() {
        let mut ts = Transys::new();
        let clock = ts.new_var();
        ts.add_input(clock);
        let toggle = ts.new_var();
        ts.add_latch(toggle, Some(Lit::FALSE), !toggle.lit());
        let mut bus = LitVec::new();
        for _ in 0..64 {
            let v = ts.new_var();
            ts.add_input(v);
            bus.push(v.lit());
        }
        let full = ts.rel.new_and(bus.iter().copied());
        ts.constraint
            .push(ts.rel.new_xnor(toggle.lit(), clock.lit()));
        ts.constraint.push(ts.rel.new_or([bus[0], bus[1]]));
        ts.constraint.push(!full);
        ts.bad.push(full);
        let (mut w, fixed) = paired(&ts, phase(&ts).unwrap()).unwrap();
        let original = w.constraint.clone();
        assert!(project_constraints(&mut w, 3));
        assert_eq!(&w.constraint[..], &original[3..5]);
        let mut s = CaDiCaL::new();
        w.load_init(&mut s);
        w.load_trans(&mut s, true);
        assert!(s.solve(&[w.bad[0]]));
        let mut trace = crate::BlCex::new();
        trace.state.push(LitVec::new());
        trace.input.push(bus);
        assert!(replay_pairs(&ts, &fixed, &trace).is_none());
        let mut engine = IC3::new(IC3Config::default(), ts.clone(), VarSymbols::default());
        engine.extend();
        engine.clock_search = Schedule::BeforeBlocking;
        assert_eq!(engine.try_clock().unwrap().result(), McResult::UNSAT);
        ts.constraint.pop();
        assert!(replay_pairs(&ts, &fixed, &trace).is_some());
    }

    #[test]
    fn broad_obligations_keep_the_environment_when_few_deletions_succeed() {
        let mut ts = Transys::new();
        let x = ts.new_var();
        ts.add_latch(x, Some(Lit::FALSE), x.lit());
        ts.bad.push(x.lit());
        let mut engine = IC3::new(IC3Config::default(), ts, VarSymbols::default());
        assert!(!engine.prefer_full_pair());
        engine.statistic.avg_po_cube_len += 64usize;
        for _ in 0..3 {
            engine.statistic.mic_drop.fail();
        }
        assert!(!engine.prefer_full_pair());
        engine.statistic.avg_po_cube_len += 192usize;
        assert!(engine.prefer_full_pair());
        engine.statistic.mic_drop.success();
        assert!(!engine.prefer_full_pair());
    }

    #[test]
    fn uniform_or_mostly_wide_constraints_keep_both_phases() {
        let mut w = Transys::new();
        let inputs: Vec<_> = (0..64).map(|_| w.new_var().lit()).collect();
        let wide = w.rel.new_and(inputs.iter().copied());
        for pair in [[inputs[0], inputs[1]], [wide, inputs[1]], [wide, wide]] {
            let original = LitVec::from([inputs[2], inputs[3], pair[0], pair[1]]);
            w.constraint = original.clone();
            assert!(!project_constraints(&mut w, 2));
            assert_eq!(w.constraint, original);
        }
    }

    #[test]
    fn early_search_is_reserved_for_broad_predecessors_in_automatic_mode() {
        let mut ts = Transys::new();
        for _ in 0..128 {
            let v = ts.new_var();
            ts.add_input(v);
        }
        for _ in 0..4096 {
            let v = ts.new_var();
            ts.add_latch(v, Some(Lit::FALSE), v.lit());
        }
        let clk = ts.latch[0];
        ts.next.insert(clk, !clk.lit());
        ts.constraint
            .push(ts.rel.new_xnor(clk.lit(), ts.input[0].lit()));
        let flag = ts.latch[1];
        ts.bad.push(flag.lit());
        let schedule = |mut cfg: IC3Config| cfg.adapt(&ts).for_system(&ts);
        assert_eq!(schedule(IC3Config::default()), Schedule::AtStall);
        let broad = ts.rel.new_and(ts.latch[2..].iter().map(|v| v.lit()));
        ts.next.insert(flag, broad);
        let mut cfg = IC3Config::default();
        assert_eq!(cfg.adapt(&ts).for_system(&ts), Schedule::BeforeBlocking);
        assert!(!cfg.adaptive);
        let mut manual = IC3Config::default();
        manual.adaptive = false;
        assert_eq!(manual.adapt(&ts).for_system(&ts), Schedule::Disabled);
    }

    #[test]
    fn both_phases_and_closure_are_required() {
        let mut ts = Transys::new();
        let input = ts.new_var();
        ts.add_input(input);
        let c = ts.new_var();
        let x = ts.new_var();
        ts.add_latch(c, Some(Lit::FALSE), !c.lit());
        ts.add_latch(x, Some(Lit::FALSE), x.lit());
        let same = ts.rel.new_xnor(c.lit(), input.lit());
        ts.constraint.push(same);
        ts.bad.push(x.lit());
        let inv = [LitVec::from(c.lit()), LitVec::from(x.lit())];
        assert_eq!(validate(&ts, &inv, || false), Some(()));
        assert!(validate(&ts, &inv, || true).is_none());
        let mut wrong = inv.clone();
        wrong[1][0] = !x.lit();
        assert!(validate(&ts, &wrong, || false).is_none());
        ts.next.insert(x, c.lit());
        assert!(validate(&ts, &inv, || false).is_none());
        ts.next.insert(x, x.lit());
        ts.bad[0] = input.lit();
        assert!(validate(&ts, &inv, || false).is_none());
        // A legal first-step error with no legal continuation.
        ts.bad[0] = !input.lit();
        ts.constraint.push(!c.lit());
        assert!(validate(&ts, &inv, || false).is_none());
    }

    #[test]
    fn closure_checks_each_group_and_the_partial_tail() {
        let n = 8 * CLOSURE_BATCH;
        let mut ts = Transys::new();
        let input = ts.new_var();
        ts.add_input(input);
        ts.bad.push(Lit::FALSE);
        let mut cubes = Vec::new();
        for _ in 0..n + 1 {
            let v = ts.new_var();
            ts.add_latch(v, Some(Lit::FALSE), v.lit());
            cubes.push(LitVec::from(v.lit()));
        }
        assert_eq!(validate(&ts, &cubes, || false), Some(()));
        for i in [0, CLOSURE_BATCH - 1, CLOSURE_BATCH, n - 1, n] {
            let x = cubes[i][0];
            ts.next.insert(x.var(), input.lit());
            assert!(validate(&ts, &cubes, || false).is_none());
            ts.next.insert(x.var(), x);
        }
    }

    #[test]
    fn specialized_predicates_require_state_only_support_and_two_step_closure() {
        let mut ts = Transys::new();
        let i = ts.new_var();
        ts.add_input(i);
        let x = ts.new_var();
        let y = ts.new_var();
        ts.add_latch(x, Some(Lit::FALSE), !x.lit());
        ts.add_latch(y, Some(Lit::FALSE), !y.lit());
        let mut paired = ts.clone();
        let gate = paired.rel.new_xor(x.lit(), y.lit());
        let input_gate = ts.rel.new_xor(i.lit(), y.lit());
        assert_eq!(gate.var(), input_gate.var());
        ts.bad.push(ts.rel.new_xor(x.lit(), y.lit()));
        let mut inv = [LitVec::from(gate)];
        let mut extended = state_predicates(&ts, &paired, &mut inv).unwrap();
        assert_ne!(inv[0][0].var(), gate.var());
        assert_eq!(validate(&extended, &inv, || false), Some(()));
        let mut invalid = [LitVec::from(input_gate)];
        assert!(state_predicates(&ts, &ts, &mut invalid).is_none());
        assert!(validate(&ts, &invalid, || false).is_none());
        extended.bad[0] = Lit::FALSE;
        assert!(validate(&extended, &[LitVec::from(!inv[0][0])], || false).is_none());
        let sticky = extended.rel.new_or([x.lit(), y.lit()]);
        extended.next.insert(y, sticky);
        assert!(validate(&extended, &inv, || false).is_none());
    }

    #[test]
    fn the_clock_must_have_a_known_phase_and_toggle() {
        let mut ts = Transys::new();
        let i = ts.new_var();
        ts.add_input(i);
        let c = ts.new_var();
        ts.add_latch(c, None, !c.lit());
        ts.constraint.push(ts.rel.new_xnor(c.lit(), i.lit()));
        ts.bad.push(ts.rel.new_xor(c.lit(), i.lit()));
        assert!(phase(&ts).is_none());
        for b in [false, true] {
            ts.init.insert(c, Lit::constant(b));
            let p = phase(&ts).unwrap();
            assert_eq!(p.polarity(), b);
            let (w, _) = paired(&ts, p).unwrap();
            assert!(w.input.is_empty() && w.latch.is_empty());
        }
        ts.next.insert(c, c.lit());
        assert!(phase(&ts).is_none());
    }
}
