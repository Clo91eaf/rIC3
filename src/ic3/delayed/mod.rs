//! Search for a delayed write on a two-phase clock. Structural guesses are
//! used only for discovery. The original transition relation is authoritative.
mod check;
mod project;
mod screen;
pub use check::{Stage, locally_closed, verify};
pub(crate) use project::candidate;
pub use project::{Projection, factors, project};

use super::{IC3, IC3Config};
use crate::{
    BlProof, Engine, EngineBase, McResult,
    frontend::{Frontend, aig::AigFrontend},
    transys::{Transys, TransysIf},
};
use aig::Aig;
use logicrs::{Lit, LitVec, LitVvec};
use std::time::Instant;

fn lift(
    ts: &Transys,
    mut search: Projection,
    cfg: &IC3Config,
    base: &EngineBase,
    start: Instant,
) -> Option<[Stage; 2]> {
    let mut stages = search.predicates();
    let model = std::mem::take(&mut search.model);
    let (aux, symbols) = Box::new(AigFrontend::new(model)).into_ts();
    if aux.latch.len() != search.original.len() {
        return None;
    }
    let mut position = vec![0; aux.rel.num_var()];
    for (v, j) in aux.latch().zip(search.original) {
        position[usize::from(v)] = j as i32;
    }
    let mut options = IC3Config::default();
    options.adaptive = false;
    options.preproc.frts = false;
    options.preproc.scorr = false;
    options.dynamic = true;
    options.drop_po = false;
    options.parent_lemma = false;
    options.rseed = cfg.rseed;
    options.time_limit = Some(
        cfg.time_limit
            .unwrap_or(60)
            .saturating_sub(start.elapsed().as_secs()),
    );
    let mut inner = IC3::new(options, aux, symbols);
    inner.set_ctrl(base.ctrl.clone());
    if inner.check()[0] != McResult::UNSAT || inner.evidence.is_some() {
        return None;
    }
    // An auxiliary cube is forbidden. Transfer only complete state cubes.
    // Projection can remove assumptions, so these clauses remain conjectures.
    for cube in inner.inner_invariant() {
        let clause = cube
            .iter()
            .map(|&l| {
                let l = inner.rst.try_restore(l)?;
                let j = *position.get(usize::from(l.var()))?;
                (j != 0).then_some(if l.polarity() { -j } else { j })
            })
            .collect::<Option<Vec<_>>>();
        if let Some(c) = clause
            && !c.is_empty()
        {
            stages[1].push(c);
        }
    }
    let convert = |clauses: Vec<Vec<i32>>| {
        clauses
            .into_iter()
            .map(|clause| {
                clause
                    .into_iter()
                    .map(|j| {
                        let v = ts.latch.get((j.unsigned_abs() as usize).checked_sub(1)?)?;
                        Some(v.lit().not_if(j < 0))
                    })
                    .collect::<Option<Vec<_>>>()
            })
            .collect::<Option<Stage>>()
    };
    let [prefix, steady] = stages;
    Some([convert(prefix)?, convert(steady)?])
}

pub(super) fn prove(
    ts: &Transys,
    src: &Aig,
    cfg: &IC3Config,
    base: &EngineBase,
    start: Instant,
) -> Option<[Stage; 2]> {
    let stop = || base.ctrl.is_terminated() || cfg.time_limit_hit(start);
    if stop()
        || src.inputs != ts.input
        || !src.latchs.iter().map(|l| l.input).eq(ts.latch())
        || ts.init.values().any(|v| v.try_constant().is_none())
        || phase(ts).is_none()
    {
        return None;
    }
    if !project::screen(ts, src)? || stop() {
        return None;
    }
    let search = project(src).ok()?;
    if stop() {
        return None;
    }
    log::info!(
        "IC3 checking a delayed write over {} state bits",
        search.original.len()
    );
    let stages = lift(ts, search, cfg, base, start)?;
    if let Err(reason) = verify(ts, &stages, true, stop) {
        log::debug!("delayed write candidate rejected: {reason}");
        return None;
    }
    log::info!(
        "IC3 verified a delayed write with {} steady clauses in {:?}",
        stages[1].len(),
        start.elapsed()
    );
    Some(stages)
}

fn phase(ts: &Transys) -> Option<Lit> {
    ts.latch().find_map(|v| {
        let b = ts.init(v)?.try_constant()?;
        (ts.next(v.lit()) == !v.lit()).then_some(v.lit().not_if(!b))
    })
}

// Every other step is reset, the first stage or the closed stage.
// A known toggling latch picks those steps for the usual induction witness.
pub(super) fn proof(mut ts: Transys, stages: [Stage; 2]) -> BlProof {
    let phase = phase(&ts).unwrap();
    let mut choices = vec![];
    let reset: Stage = ts.inits().iter().map(|c| c.to_vec()).collect();
    for clauses in std::iter::once(reset).chain(stages) {
        let conjuncts = clauses
            .into_iter()
            .map(|c| ts.rel.new_or(c))
            .collect::<Vec<_>>();
        choices.push(ts.rel.new_and(conjuncts));
    }
    let invariant = ts.rel.new_or(choices);
    crate::kind::Kind::induction_proof(
        ts,
        2,
        LitVvec::from_iter([LitVec::from([phase, !invariant])]),
        0,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::transys::unroll::TransysUnroll;
    use cadical::CaDiCaL;
    use logicrs::satif::Satif;

    #[test]
    fn filter_requires_a_live_field_that_clears_with_occupancy() {
        let mut ts = Transys::new();
        let clock = ts.new_var();
        ts.add_input(clock);
        let phase = ts.new_var();
        ts.add_latch(phase, Some(Lit::FALSE), !phase.lit());
        let a = ts.new_var();
        let b = ts.new_var();
        ts.add_latch(a, Some(Lit::FALSE), a.lit());
        ts.add_latch(b, Some(Lit::FALSE), b.lit());
        ts.bad
            .push(ts.rel.new_and([!clock.lit(), a.lit(), !b.lit()]));
        assert_eq!(screen::plausible(&ts, 1, &[-1]), Some(true));
        // Clearing a slot while retaining an unrelated field breaks the test.
        let reset = ts.new_var();
        ts.add_input(reset);
        ts.next.insert(b, ts.rel.new_and([!reset.lit(), b.lit()]));
        assert_eq!(screen::plausible(&ts, 1, &[-1]), Some(false));
        // Impossible occupancy must not count as a valid clearing relation.
        ts.next.insert(a, Lit::FALSE);
        assert_eq!(screen::plausible(&ts, 1, &[-1]), Some(false));
    }

    #[test]
    fn alternating_history_discharges_the_original_property() {
        let mut ts = Transys::new();
        let clk = ts.new_var();
        ts.add_latch(clk, Some(Lit::FALSE), !clk.lit());
        let a = ts.new_var();
        let b = ts.new_var();
        let c = ts.new_var();
        ts.add_latch(a, Some(Lit::FALSE), Lit::TRUE);
        ts.add_latch(b, Some(Lit::FALSE), a.lit());
        ts.add_latch(c, Some(Lit::FALSE), b.lit());
        ts.bad.push(ts.rel.new_and([!a.lit(), c.lit()]));
        let stages = [
            vec![vec![a.lit()], vec![b.lit()], vec![!c.lit()]],
            vec![vec![a.lit()], vec![b.lit()], vec![c.lit()]],
        ];
        assert!(verify(&ts, &stages, true, || true).is_err());
        verify(&ts, &stages, true, || false).unwrap();
        let witness = proof(ts, stages).proof;
        let mut u = TransysUnroll::new(&witness);
        u.unroll_to(1);
        let mut base = CaDiCaL::new();
        witness.load_init(&mut base);
        u.load_trans(&mut base, 0, true);
        assert!(base.solve(&[]));
        assert!(!base.solve(&[witness.bad[0]]));
        let mut step = CaDiCaL::new();
        u.load_trans(&mut step, 0, true);
        u.load_trans(&mut step, 1, true);
        assert!(step.solve(&[!witness.bad[0]]));
        assert!(!step.solve(&[!witness.bad[0], u.lit_next(witness.bad[0], 1)]));
    }
}
