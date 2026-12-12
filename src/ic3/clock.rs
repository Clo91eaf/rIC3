//! Learn an invariant for alternate states, then check it on the original
//! system. In particular an error on the first transition need not have a
//! legal continuation. A proof of the paired system alone is insufficient.

use super::{IC3, IC3Config};
use crate::{
    Engine, McResult,
    transys::{Transys, TransysIf, certify::Restore, unroll::TransysUnroll},
};
use cadical::CaDiCaL;
use logicrs::{Lit, LitVec, LitVvec, Var, VarLMap, VarSymbols, satif::Satif};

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

fn paired(ts: &Transys, phase: Lit) -> Option<Transys> {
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
    for _ in 0..8 {
        let mut changed = false;
        'clause: for c in w.trans() {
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
    Some(w)
}

// A cube is forbidden at every even state. Check initial exclusion,
// safety of both steps, and closure for each forbidden cube. Variables
// in the SAT instance are allocated only for the cones being checked.
fn validate(ts: &Transys, cubes: &[LitVec], stop: impl Fn() -> bool) -> Option<()> {
    let mut latch = vec![false; ts.rel.num_var()];
    for v in ts.latch() {
        latch[usize::from(v)] = true;
    }
    for cube in cubes {
        if cube.iter().any(|&l| !latch[idx(l)])
            || !cube
                .iter()
                .any(|l| ts.init(l.var()) == Some(Lit::constant(!l.polarity())))
        {
            return None;
        }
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
    let mut stack = vec![];
    for k in 0..2 {
        for l in ts.constraint() {
            let v = remap(u.lit_next(l, k), &mut solver);
            solver.add_clause(&[v]);
            stack.push((k, l.var()));
        }
        stack.push((k, ts.bad[0].var()));
        if k == 1 {
            for q in cubes {
                stack.extend(q.iter().map(|&l| (k, ts.next(l).var())));
            }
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
    for q in cubes {
        clause.clear();
        clause.extend(q.iter().map(|&l| remap(u.lit_next(l, 2), &mut solver)));
        if stop() || solver.solve_limited(&clause, 100_000)? {
            return None;
        }
    }
    Some(())
}

impl IC3 {
    pub(super) fn try_clock(&mut self) -> Option<()> {
        if std::mem::take(&mut self.clock_search) == Schedule::Disabled || self.is_interrupted() {
            return None;
        }
        let ts = &self.ots;
        let phase = phase(ts)?;
        let w = paired(ts, phase)?;
        let mut cfg = IC3Config::default();
        cfg.adaptive = false;
        cfg.preproc.scorr = false;
        cfg.preproc.frts = false;
        // Try a different generalization policy after a stalled search.
        // Keep the dynamic policy for very large arrays or input buses,
        // where recursive CTG queries tend to be more expensive.
        let diversify = self.cfg.adaptive && ts.latch.len() < 65536 && ts.input.len() < 1024;
        cfg.dynamic = !diversify;
        cfg.mab = diversify;
        cfg.drop_po = false;
        cfg.rseed = self.cfg.rseed;
        cfg.time_limit = Some(self.cfg.time_limit.map_or(90, |t| {
            t.saturating_sub(self.statistic.time.time().as_secs())
                .min(90)
        }));
        let mut inner = Self::new(cfg, w, VarSymbols::default());
        if diversify {
            inner.inf_solver.dcs.keep_binary_order = true;
            inner.lift.keep_binary_order();
        }
        inner.set_ctrl(self.ctrl.clone());
        if !matches!(inner.check()[0], McResult::UNSAT) {
            return None;
        }
        let mut cubes = inner.invariant();
        drop(inner);
        cubes.push(LitVec::from(!phase));
        validate(ts, &cubes, || self.is_interrupted())?;
        log::info!(
            "IC3 verified {} clauses across a two-step clock cycle",
            cubes.len()
        );
        // Strengthen the original property only in the initial phase.
        // This property is 2-inductive because the phase toggles.
        cubes.pop();
        self.clock_invariant = Some(LitVvec::from_iter(cubes.into_iter().map(|mut q| {
            q.push(phase);
            q
        })));
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
            let w = paired(&ts, p).unwrap();
            assert!(w.input.is_empty() && w.latch.is_empty());
        }
        ts.next.insert(c, c.lit());
        assert!(phase(&ts).is_none());
    }
}
