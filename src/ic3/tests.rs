use super::*;
use crate::{
    McState,
    bmc::{BMC, BMCConfig},
    tracer::{StateTracerIf, TracerIf, state_channel_tracer},
};

/// Two-bit counter from zero; bad when equal to `bad`.
fn counter(bad: usize) -> Transys {
    let mut ts = Transys::new();
    let lo = ts.new_var();
    let hi = ts.new_var();
    let next_hi = ts.rel.new_xor(lo.lit(), hi.lit());
    ts.add_latch(lo, Some(Lit::FALSE), !lo.lit());
    ts.add_latch(hi, Some(Lit::FALSE), next_hi);
    let is_bad = ts.rel.new_and([
        lo.lit().not_if((bad & 1) == 0),
        hi.lit().not_if((bad & 2) == 0),
    ]);
    ts.bad.push(is_bad);
    ts
}

/// Latch stuck at zero, bad when set; the property is inductive.
fn stuck_latch() -> Transys {
    let mut ts = Transys::new();
    let latch = ts.new_var();
    ts.add_latch(latch, Some(Lit::FALSE), latch.lit());
    ts.bad.push(latch.lit());
    ts
}

fn ic3(end: usize, pred_prop: bool, ts: Transys) -> IC3 {
    let mut cfg = IC3Config::default();
    cfg.end = end;
    cfg.pred_prop = pred_prop;
    IC3::new(cfg, ts, VarSymbols::default())
}

/// Runs the engine and returns its result and the traced state events.
fn run(mut engine: impl Engine) -> (McResult, Vec<McResult>) {
    let (tx, rx) = state_channel_tracer();
    engine.add_tracer(Box::new(tx));
    let result = engine.check()[0];
    let events = rx
        .try_iter()
        .filter_map(|(_, state)| match state {
            McState::Waiting => None,
            McState::Running(d) => Some(McResult::Unknown(d)),
            McState::Finished(res) => Some(res),
        })
        .collect();
    (result, events)
}

#[test]
fn results_and_traces_match_bmc() {
    for (bad, end) in [(0, 0), (3, 0), (3, 2), (3, 3), (3, usize::MAX)] {
        let mut cfg = BMCConfig::default();
        cfg.end = end;
        let expected = run(BMC::new(cfg, counter(bad)));
        for pred_prop in [false, true] {
            assert_eq!(
                run(ic3(end, pred_prop, counter(bad))),
                expected,
                "bad={bad}, end={end}, pred_prop={pred_prop}"
            );
        }
    }
}

struct TerminateAtDepth(Arc<dyn TerminateCtrl>, usize);

impl TracerIf for TerminateAtDepth {}

#[intertrait::cast_to]
impl StateTracerIf for TerminateAtDepth {
    fn trace_state(&mut self, _: usize, state: McState) {
        if state == McState::Running(Some(self.1)) {
            self.0.terminate();
        }
    }
}

#[test]
fn termination_reports_the_last_completed_depth() {
    for pred_prop in [false, true] {
        let mut engine = ic3(usize::MAX, pred_prop, counter(3));
        engine.add_tracer(Box::new(TerminateAtDepth(engine.get_ctrl(), 2)));
        let (result, events) = run(engine);
        assert_eq!(result, McResult::Unknown(Some(1)), "pred_prop={pred_prop}");
        assert_eq!(
            events,
            vec![
                McResult::Unknown(Some(0)),
                McResult::Unknown(Some(1)),
                McResult::Unknown(Some(2)),
                McResult::Unknown(Some(1)),
            ]
        );
    }
}

#[test]
fn bound_does_not_prevent_a_proof() {
    for end in [10, usize::MAX] {
        let (result, events) = run(ic3(end, false, stuck_latch()));
        assert_eq!(result, McResult::UNSAT);
        assert_eq!(events.iter().filter(|&&r| r == McResult::UNSAT).count(), 1);
    }
}

/// A constrained input propagates through a delay line. Each latch stays
/// in the property cone. There are no short counterexamples to sample.
fn delay_line(enabled: bool) -> Transys {
    delay_line_of_length(enabled, 20)
}

fn delay_line_of_length(enabled: bool, length: usize) -> Transys {
    let mut ts = Transys::new();
    let input = ts.new_var();
    ts.add_input(input);
    ts.constraint.push(input.lit().not_if(!enabled));
    let mut next = input.lit();
    for _ in 0..length {
        let latch = ts.new_var();
        ts.add_latch(latch, Some(Lit::FALSE), next);
        next = latch.lit();
    }
    ts.bad.push(next);
    ts
}

#[test]
fn lookahead_preserves_frames_and_returns_a_concrete_trace() {
    let mut engine = ic3(usize::MAX, false, delay_line(true));
    engine.extend();
    for n in 1..=2 {
        engine.statistic.num_mic = n * 32;
        assert_eq!(engine.probe_cex(), None);
        assert_eq!(engine.completed_depth, None);
        assert_eq!(engine.level(), 0);
    }
    engine.statistic.num_mic = 96;
    assert_eq!(engine.probe_cex(), Some(20));
    let cex = engine.cex();
    assert_eq!(cex.len(), 21);
    let bad = engine.ots.bad[0];
    assert!(cex.state[20].contains(&bad));
    for inputs in cex.input {
        assert!(inputs.contains(&engine.ots.input[0].lit()));
    }
}

#[test]
fn lookahead_respects_constraints_and_explicit_bounds() {
    for (enabled, end) in [(false, usize::MAX), (true, 10)] {
        let mut engine = ic3(end, false, delay_line(enabled));
        engine.extend();
        for n in 1..=4 {
            engine.statistic.num_mic = n * 32;
            assert_eq!(engine.probe_cex(), None);
        }
        assert_eq!(engine.result[0], McResult::Unknown(None));
    }
}

#[test]
fn adaptive_search_leaves_explicit_strategies_alone() {
    for args in [
        ["ic3", "--adaptive", "false"],
        ["ic3", "--ctg-limit", "2"],
        ["ic3", "--end", "10"],
    ] {
        let cfg = EngineConfig::parse_from(["", args[0], args[1], args[2]])
            .into_ic3()
            .unwrap();
        let engine = IC3::new(cfg, delay_line(true), VarSymbols::default());
        assert!(!engine.cfg.adaptive);
    }
}

#[test]
fn simulation_checks_the_original_transition_system() {
    let mut engine = ic3(usize::MAX, false, delay_line_of_length(true, 70));
    assert_eq!(engine.check()[0], McResult::SAT(70));
    let trace = engine.simulated.as_ref().unwrap();
    assert_eq!(trace.len(), 71);
    let ts = &engine.ots;
    assert_eq!(trace.replay_complete(ts, true), Some(0));
    for k in 0..trace.len() {
        assert!(trace.input[k].contains(&ts.input[0].lit()));
        assert_eq!(trace.state[k].contains(&ts.bad[0]), k == 70);
    }
    let mut fake = trace.clone();
    fake.input[70][0] = !fake.input[70][0];
    assert_eq!(fake.replay_complete(ts, true), None);
    for k in [0, 17, 70] {
        let mut fake = trace.clone();
        fake.state[k][0] = !fake.state[k][0];
        assert_eq!(fake.replay_complete(ts, true), None);
    }
    let mut partial = trace.clone();
    partial.state[6].clear();
    assert_eq!(partial.replay_complete(ts, true), None);
    partial.exact_state(ts, true);
    assert_eq!(partial.replay_complete(ts, true), Some(0));
}

#[test]
fn simulation_cannot_prove_safety_or_override_bounds() {
    for (enabled, end) in [(false, usize::MAX), (true, 30)] {
        let engine = ic3(end, false, delay_line_of_length(enabled, 70));
        assert!(engine.simulate_cex().is_none());
    }
}

#[test]
fn refinement_budget_restores_concrete_lifting() {
    for enabled in [false, true] {
        let mut ts = delay_line(enabled);
        let constraint = ts.constraint[0];
        ts.constraint.push(constraint);
        let mut engine = ic3(usize::MAX, false, ts);
        assert!(engine.cfg.abs_cst && engine.cfg.abs_trans);
        assert_eq!(engine.check_cex_by_bmc(65), None);
        engine.restart_concrete();
        assert!(!engine.cfg.abs_cst && !engine.cfg.abs_trans);
        assert!(engine.localabs.cex().is_none());
        assert_eq!(
            engine.check()[0],
            if enabled {
                McResult::SAT(20)
            } else {
                McResult::UNSAT
            }
        );
    }
}

#[test]
fn interrupted_induction_is_not_a_proof() {
    let mut engine = ic3(usize::MAX, false, counter(3));
    let cube = [engine.tsctx.latch[0].lit()];
    let solver = &mut engine.inf_solver;
    assert_eq!(solver.try_inductive(&cube, true, vec![], Some(0)), None);
    // The next query must discard temporary constraints from the abort.
    assert!(!solver.inductive(&cube, false));
}

#[test]
fn paired_search_diversifies_after_a_concentrated_stall() {
    let mut engine = ic3(usize::MAX, false, counter(3));
    engine.retry = Some((1280, Retry::InternalThenScorr));
    for _ in 0..3 {
        engine.extend();
    }
    let lo = engine.tsctx.latch[0].lit();
    let hi = engine.tsctx.latch[1].lit();
    engine.add_lemma(2, LitVec::from([lo, hi].as_slice()), false, None);
    engine.statistic.num_mic = 1279;
    assert!(engine.paired_parent_bias());
    engine.statistic.num_mic += 1;
    assert!(!engine.paired_parent_bias());
    engine.add_lemma(1, LitVec::from(hi), false, None);
    assert!(engine.paired_parent_bias());
    engine.add_lemma(2, LitVec::from(hi), false, None);
    assert!(!engine.paired_parent_bias());
    engine.retry = Some((256, Retry::BasicThenScorr));
    assert!(engine.paired_parent_bias());
    engine.retry = None;
    assert!(engine.paired_parent_bias());
}

#[test]
fn paired_internal_search_uses_the_first_deletion_results() {
    let mut engine = ic3(usize::MAX, false, counter(3));
    engine.cfg.inn = true;
    engine.clock_search = clock::Schedule::AtStall;
    for _ in 0..8 {
        engine.extend();
    }
    engine.statistic.num_mic = 511;
    assert!(!engine.clock_due());
    engine.statistic.num_mic = 512;
    assert!(engine.clock_due());
    assert!(engine.internal_parent_bias());
    engine.extend();
    for _ in 0..3 {
        engine.statistic.mic_drop.fail();
    }
    engine.statistic.num_mic = 127;
    assert!(!engine.clock_due());
    assert!(engine.internal_parent_bias());
    engine.statistic.num_mic = 128;
    assert!(engine.clock_due());
    assert!(!engine.internal_parent_bias());
    engine.wide_probe = Some(Box::new(counter(3)));
    assert!(!engine.clock_due());
    engine.cfg.inn = false;
    assert!(engine.internal_parent_bias());
    engine.cfg.inn = true;
    engine.statistic.mic_drop.success();
    assert!(engine.internal_parent_bias());
}

#[test]
fn early_clock_attempt_uses_lemmas_reaching_the_fresh_frame() {
    let mut engine = ic3(usize::MAX, false, counter(3));
    engine.clock_search = clock::Schedule::AtStall;
    engine.retry = Some((1280, Retry::InternalThenScorr));
    for _ in 0..8 {
        engine.extend();
    }
    engine.statistic.num_mic = 128;
    assert!(!engine.clock_due());
    engine.extend();
    engine.statistic.num_mic = 127;
    assert!(!engine.clock_due());
    engine.statistic.num_mic = 128;
    assert!(engine.clock_due());
    let lo = engine.tsctx.latch[0].lit();
    let hi = engine.tsctx.latch[1].lit();
    engine.add_lemma(2, LitVec::from(hi), false, None);
    assert!(!engine.paired_parent_bias());
    engine.add_lemma(8, LitVec::from(lo), false, None);
    assert!(engine.paired_parent_bias());
    engine.statistic.num_down += 1;
    assert!(!engine.clock_due());
}

#[test]
fn mid_frame_clock_attempt_waits_for_depth_and_pending_lookahead() {
    let mut engine = ic3(usize::MAX, false, counter(3));
    engine.clock_search = clock::Schedule::AtStall;
    engine.retry = Some((1280, Retry::InternalThenScorr));
    for _ in 0..12 {
        engine.extend();
    }
    engine.statistic.num_mic = 256;
    engine.statistic.num_down += 1;
    assert!(!engine.clock_due());
    engine.extend();
    engine.statistic.num_down += 1;
    engine.statistic.num_mic = 255;
    assert!(!engine.clock_due());
    engine.statistic.num_mic = 256;
    assert!(engine.clock_due());
    engine.wide_probe = Some(Box::new(counter(3)));
    assert!(!engine.clock_due());
    engine.wide_probe = None;
    engine.retry = Some((256, Retry::BasicThenScorr));
    assert!(!engine.clock_due());
}

#[test]
fn wide_clock_attempt_leaves_cheap_pipeline_prefixes_alone() {
    let mut ts = counter(3);
    for _ in 0..1024 {
        let input = ts.new_var();
        ts.add_input(input);
    }
    let mut engine = ic3(usize::MAX, false, ts);
    engine.clock_search = clock::Schedule::AtStall;
    engine.retry = Some((1280, Retry::InternalThenScorr));
    for _ in 0..8 {
        engine.extend();
    }
    engine.statistic.num_mic = 255;
    assert!(!engine.clock_due());
    engine.statistic.num_mic = 256;
    assert!(engine.clock_due());
    engine.wide_probe = Some(Box::new(counter(3)));
    assert!(!engine.clock_due());
    engine.wide_probe = None;
    engine.extend();
    engine.statistic.num_mic = 191;
    assert!(!engine.clock_due());
    engine.statistic.num_mic = 192;
    assert!(engine.clock_due());
    engine.clock_search = clock::Schedule::Disabled;
    assert!(!engine.clock_due());
}

#[test]
fn concentrated_stall_changes_generalization_after_correspondence() {
    let mut engine = ic3(usize::MAX, false, counter(3));
    for _ in 0..=12 {
        engine.extend();
    }
    engine.retry = Some((1280, Retry::InternalThenScorr));
    engine.statistic.num_down = 4096;
    assert!(engine.retry_probe().is_none());
    engine.restart_concrete();
    assert!(engine.cfg.mab && engine.cfg.preproc.scorr && engine.cfg.preproc.frts);
    assert!(!engine.cfg.drop_po);
    assert_eq!(engine.check()[0], McResult::SAT(3));
}

#[test]
fn strategy_changes_preserve_progress_and_control() {
    let mut engine = ic3(usize::MAX, false, counter(3));
    let control = engine.ctrl.clone();
    engine.retry = Some((100, Retry::InternalThenScorr));
    engine.statistic.num_mic = 100;
    assert_eq!(engine.complete_depth(1), None);
    engine.restart_concrete();
    assert!(engine.cfg.inn && engine.cfg.ctg && !engine.cfg.preproc.scorr);
    assert_eq!(engine.cfg.ctg_max, 1);
    assert!(matches!(engine.retry, Some((2660, Retry::Scorr))));
    engine.restart_concrete();
    assert!(!engine.cfg.inn && engine.cfg.ctg && engine.cfg.preproc.scorr);
    assert_eq!(engine.cfg.ctg_max, 3);
    assert!(engine.retry.is_none());
    assert!(Arc::ptr_eq(&control, &engine.ctrl));
    assert_eq!(engine.completed_depth, Some(1));
    assert_eq!(engine.result[0], McResult::Unknown(Some(1)));
    assert_eq!(engine.check()[0], McResult::SAT(3));
}

#[test]
fn input_sampling_requires_a_concrete_step() {
    let mut ts = Transys::new();
    for _ in 0..128 {
        let input = ts.new_var();
        ts.add_input(input);
    }
    let latch = ts.new_var();
    let low_bit = ts.input[31].lit();
    ts.add_latch(latch, Some(Lit::FALSE), low_bit);
    ts.bad.push(latch.lit());
    let engine = ic3(usize::MAX, false, ts.clone());
    let trace = engine.probe_words().unwrap();
    assert_eq!(trace.len(), 2);
    assert_eq!(trace.replay_complete(&ts, true), Some(0));
    assert!(ic3(0, false, ts.clone()).probe_words().is_none());
    ts.constraint.push(!low_bit);
    assert!(ic3(usize::MAX, false, ts).probe_words().is_none());
}

#[test]
fn induction_uses_a_proven_prefix_and_checks_every_missing_base_case() {
    for enabled in [true, false] {
        let mut engine = ic3(usize::MAX, false, delay_line(enabled));
        assert_eq!(engine.try_induction(16), None);
        // A twenty-stage line initialized to zero is safe through step 16.
        assert_eq!(engine.complete_depth(16), None);
        if enabled {
            assert_eq!(engine.try_induction(16), Some(McResult::SAT(20)));
            assert_eq!(engine.cex().replay_complete(&engine.ots, true), Some(0));
            assert!(engine.induction_depth.is_none());
        } else {
            assert_eq!(engine.try_induction(16), Some(McResult::UNSAT));
            assert_eq!(engine.induction_depth, Some(20));
            assert!(engine.proof().proof.latch.len() > engine.ots.latch.len());
        }
    }
}

#[test]
fn relational_induction_needs_both_base_and_arbitrary_state_queries() {
    for case in 0..3 {
        let mut ts = Transys::new();
        for _ in 0..256 {
            let input = ts.new_var();
            ts.add_input(input);
        }
        let reset = ts.new_var();
        let valid = ts.new_var();
        let active = ts.rel.new_or([!reset.lit(), valid.lit()]);
        ts.add_latch(reset, Some(Lit::FALSE), Lit::TRUE);
        ts.add_latch(valid, Some(Lit::FALSE), active);
        // A pulse leaves this line at depth six, even though a seven
        // step path from an arbitrary state can no longer see it.
        let mut driver = if case == 1 { !reset.lit() } else { Lit::FALSE };
        for i in 0..6 {
            let q = ts.new_var();
            let next = if case == 2 && i == 5 { q.lit() } else { driver };
            ts.add_latch(q, Some(Lit::FALSE), next);
            driver = q.lit();
        }
        ts.bad.push(driver);
        for _ in 8..128 {
            let q = ts.new_var();
            ts.add_latch(q, None, q.lit());
        }
        let mut engine = ic3(usize::MAX, false, ts);
        assert!(engine.try_induction(5).is_none());
        engine.complete_depth(5);
        assert_eq!(
            engine.try_induction(5),
            (case == 0).then_some(McResult::UNSAT)
        );
        assert_eq!(engine.induction_depth, (case == 0).then_some(7));
    }
}

#[test]
fn closed_set_covers_every_choice_and_checks_bad_before_blocking() {
    let mut ts = Transys::new();
    let input = ts.new_var();
    ts.add_input(input);
    let a = ts.new_var();
    let b = ts.new_var();
    ts.add_latch(a, Some(Lit::FALSE), input.lit());
    ts.add_latch(b, Some(Lit::FALSE), input.lit());
    ts.bad.push(ts.rel.new_xor(a.lit(), b.lit()));
    let engine = ic3(usize::MAX, false, ts.clone());
    let states = engine.reachable_states().unwrap();
    assert_eq!(states.len(), 2);
    assert!(states.contains(&vec![a.lit(), b.lit()]));
    let proof = engine.reachable_proof(&states);
    assert_eq!(proof.proof.latch.len(), 2);

    // Both input choices lead to previously seen states, and one is bad.
    ts.bad[0] = ts.rel.new_and([a.lit(), !input.lit()]);
    let engine = ic3(usize::MAX, false, ts.clone());
    assert!(engine.reachable_states().is_none());
    ts.constraint.push(input.lit());
    assert_eq!(
        ic3(usize::MAX, false, ts.clone())
            .reachable_states()
            .unwrap()
            .len(),
        2
    );
    ts.init.remove(&a);
    assert!(ic3(usize::MAX, false, ts).reachable_states().is_none());
}

#[test]
fn closed_set_falls_back_on_budget_exhaustion() {
    let mut ts = Transys::new();
    for _ in 0..10 {
        let i = ts.new_var();
        ts.add_input(i);
        let a = ts.new_var();
        ts.add_latch(a, Some(Lit::FALSE), i.lit());
    }
    ts.bad.push(Lit::FALSE);
    assert!(ic3(usize::MAX, false, ts).reachable_states().is_none());
}

#[test]
fn relational_path_can_cross_the_unrolling_limit() {
    let mut ts = Transys::new();
    let reset = ts.new_var();
    ts.add_latch(reset, Some(Lit::FALSE), Lit::TRUE);
    let valid = ts.new_var();
    let next = ts.rel.new_or([!reset.lit(), valid.lit()]);
    ts.add_latch(valid, Some(Lit::FALSE), next);
    let mut previous = valid.lit();
    for _ in 0..9 {
        let q = ts.new_var();
        ts.add_latch(q, Some(Lit::FALSE), previous);
        previous = q.lit();
    }
    for _ in 0..128 {
        let v = ts.new_var();
        ts.add_input(v);
        let q = ts.new_var();
        ts.add_latch(q, None, v.lit());
    }
    ts.bad.push(previous);
    let engine = ic3(usize::MAX, false, ts.clone());
    let trace = engine.probe_relational(6).unwrap();
    assert_eq!(trace.len(), 11);
    assert_eq!(trace.replay_complete(&ts, true), Some(0));
    ts.constraint.push(!previous);
    assert!(ic3(usize::MAX, false, ts).probe_relational(6).is_none());
}

#[test]
fn simulation_preserves_short_pulses_with_few_controls() {
    let mut ts = Transys::new();
    let mut data = Vec::new();
    for _ in 0..24 {
        let v = ts.new_var();
        ts.add_input(v);
        data.push(v.lit());
    }
    let low = ts.rel.new_and(data.iter().copied().map(|l| !l));
    let high = ts.rel.new_and(data);
    let first = ts.new_var();
    ts.add_latch(first, Some(Lit::FALSE), low);
    let second = ts.new_var();
    ts.add_latch(second, Some(Lit::FALSE), first.lit());
    for _ in 0..100 {
        let q = ts.new_var();
        ts.add_latch(q, Some(Lit::FALSE), q.lit());
    }
    ts.constraint.push(!ts.latch[2].lit());
    ts.bad
        .push(ts.rel.new_and([high, first.lit(), second.lit()]));
    let engine = ic3(usize::MAX, false, ts.clone());
    let trace = engine.simulate_cex().unwrap();
    assert_eq!(trace.len(), 3);
    assert_eq!(trace.replay_complete(&ts, true), Some(0));
}

#[test]
fn broad_properties_keep_concrete_ctgs_only_with_a_known_reset() {
    let mut ts = Transys::new();
    for _ in 0..128 {
        let i = ts.new_var();
        ts.add_input(i);
        let v = ts.new_var();
        ts.add_latch(v, Some(Lit::FALSE), i.lit());
    }
    let broad = ts.rel.new_and(ts.latch.iter().map(|v| v.lit()));
    ts.bad.push(broad);
    let mut cfg = IC3Config::default();
    cfg.adapt(&ts);
    cfg.validate();
    assert!(!cfg.inn && !cfg.drop_po && !cfg.preproc.scorr);
    assert_eq!((cfg.ctg_limit, cfg.ctg_max), (8, 5));
    ts.bad[0] = ts.latch[0].lit();
    let mut cfg = IC3Config::default();
    cfg.adapt(&ts);
    assert!(cfg.inn);
    ts.bad[0] = broad;
    ts.init.remove(&ts.latch[0]);
    let mut cfg = IC3Config::default();
    cfg.adapt(&ts);
    assert!(cfg.inn);
}

#[test]
fn broad_preimage_keeps_a_single_concrete_search() {
    let mut ts = Transys::new();
    for _ in 0..128 {
        let i = ts.new_var();
        ts.add_input(i);
    }
    ts.constraint.push(ts.input[0].lit());
    let data: Vec<_> = (0..4096).map(|_| ts.new_var()).collect();
    let combined = ts.rel.new_and(data[1..].iter().map(|v| v.lit()));
    ts.add_latch(data[0], Some(Lit::FALSE), combined);
    for &v in &data[1..] {
        ts.add_latch(v, Some(Lit::FALSE), v.lit());
    }
    ts.bad.push(data[0].lit());
    let mut cfg = IC3Config::default();
    cfg.adapt(&ts);
    assert!(!cfg.adaptive && !cfg.drop_po && !cfg.preproc.scorr);
    assert_eq!((cfg.ctg_limit, cfg.ctg_max), (8, 5));
    ts.bad[0] = combined;
    let mut cfg = IC3Config::default();
    cfg.adapt(&ts);
    assert!(cfg.adaptive && cfg.drop_po);
    ts.bad[0] = data[1].lit();
    let mut cfg = IC3Config::default();
    cfg.adapt(&ts);
    assert!(cfg.adaptive && cfg.drop_po);
}

#[test]
fn large_weakly_initialized_state_uses_contextual_generalization() {
    let mut ts = Transys::new();
    for _ in 0..16384 {
        let v = ts.new_var();
        ts.add_latch(v, None, v.lit());
    }
    ts.bad.push(ts.latch[0].lit());
    let mut cfg = IC3Config::default();
    cfg.adapt(&ts);
    cfg.validate();
    assert!(cfg.mab && !cfg.drop_po && !cfg.preproc.scorr);
}

#[test]
fn weak_initialization_on_wide_machines_selects_literal_deletion() {
    let mut ts = Transys::new();
    for _ in 0..1024 {
        let i = ts.new_var();
        ts.add_input(i);
    }
    ts.constraint.push(ts.input[0].lit());
    for _ in 0..4096 {
        let v = ts.new_var();
        ts.add_latch(v, None, v.lit());
    }
    ts.bad.push(ts.latch[0].lit());
    let mut cfg = IC3Config::default();
    cfg.adapt(&ts);
    assert!(!cfg.ctg && !cfg.adaptive && !cfg.preproc.scorr && !cfg.preproc.frts);
    let mut manual = IC3Config::default();
    manual.adaptive = false;
    manual.adapt(&ts);
    assert!(manual.ctg && manual.preproc.scorr && manual.preproc.frts);
    for _ in 1024..4096 {
        let i = ts.new_var();
        ts.add_input(i);
    }
    let mut wide = IC3Config::default();
    wide.adapt(&ts);
    assert!(wide.adaptive && wide.ctg);
}

#[test]
fn compact_enumeration_checks_both_input_values_and_falls_back_on_bad() {
    // The low nine latches form a shift register. The remaining seven
    // stay zero. Each reachable state has two distinct successors.
    let mut ts = Transys::new();
    let input = ts.new_var();
    ts.add_input(input);
    let mut next = input.lit();
    let mut high = Vec::new();
    for i in 0..16 {
        let v = ts.new_var();
        if i < 9 {
            ts.add_latch(v, Some(Lit::FALSE), next);
            next = v.lit();
        } else {
            ts.add_latch(v, Some(Lit::FALSE), v.lit());
            high.push(v.lit());
        }
    }
    ts.bad.push(ts.rel.new_or(high));
    assert!(reachable::compact(&ts));
    let engine = ic3(usize::MAX, false, ts.clone());
    assert_eq!(engine.reachable_states().unwrap().len(), 512);
    ts.bad[0] = next;
    let engine = ic3(usize::MAX, false, ts);
    assert!(engine.reachable_states().is_none());
    assert_eq!(run(engine).0, McResult::SAT(9));
}

#[test]
fn proved_first_sample_keeps_the_second_lookahead() {
    let mut ts = delay_line(true);
    ts.bad[0] = ts.rel.new_or([ts.latch[9].lit(), ts.bad[0]]);
    let mut engine = ic3(usize::MAX, false, ts);
    engine.extend();
    engine.completed_depth = Some(6);
    engine.statistic.num_mic = 32;
    assert_eq!(engine.probe_cex(), Some(10));
    assert_eq!(engine.cex().len(), 11);
    assert_eq!(engine.completed_depth, Some(6));
}

#[test]
fn sparse_initialization_keeps_ctg_on_compact_input_relations() {
    let mut ts = Transys::new();
    for _ in 0..512 {
        let v = ts.new_var();
        ts.add_input(v);
    }
    for i in 0..128 {
        let q = ts.new_var();
        ts.add_latch(q, (i < 2).then_some(Lit::FALSE), ts.input[i].lit());
    }
    ts.bad.push(ts.latch[0].lit());
    let mut cfg = IC3Config::default();
    cfg.adapt(&ts);
    assert!(cfg.inn && cfg.ctg);
    let mut explicit = IC3Config {
        ctg: false,
        ..IC3Config::default()
    };
    explicit.adapt(&ts);
    assert!(!explicit.ctg && !explicit.adaptive);
    for q in ts.latch.clone() {
        ts.add_init(q, Lit::FALSE);
    }
    let mut dense = IC3Config::default();
    dense.adapt(&ts);
    assert!(dense.inn && !dense.ctg);
}

#[test]
fn wide_input_bus_keeps_the_concrete_transition_relation() {
    let mut ts = Transys::new();
    for _ in 0..512 {
        let v = ts.new_var();
        ts.add_input(v);
    }
    for i in 0..1024 {
        let v = ts.new_var();
        ts.add_latch(v, None, ts.input[i % 512].lit());
    }
    ts.bad.push(ts.latch[0].lit());
    ts.constraint.push(ts.input[0].lit());
    let mut cfg = IC3Config::default();
    cfg.adapt(&ts);
    assert!(cfg.adaptive && !cfg.preproc.scorr && !cfg.preproc.frts);
    let mut manual = IC3Config::default();
    manual.adaptive = false;
    manual.adapt(&ts);
    assert!(manual.preproc.scorr && manual.preproc.frts);
}
