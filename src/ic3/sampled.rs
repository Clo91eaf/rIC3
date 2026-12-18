//! Prove a property using a bounded history of transitions that can
//! change a projection of the state. Unobserved registers are free to
//! change between samples, including immediately before the bad output.
use super::IC3;
use crate::{
    BlProof,
    transys::{Transys, TransysIf},
};
use logicrs::{Lit, LitVec, Var, satif::Satif};

struct Window {
    ts: Transys,
    keep: Vec<Var>,
    sample: Lit,
    depth: usize,
    phase: Vec<Lit>,
    controls: Vec<Lit>,
}

impl Window {
    // Try the most widely shared input controls. A missed control only
    // makes the test less useful. Verify the hold condition separately
    // on every retained bit under the original constraints.
    fn discover(mut ts: Transys, depth: usize, stop: &impl Fn() -> bool) -> Option<Self> {
        let mut counts = vec![0usize; ts.rel.num_var()];
        for v in ts.latch() {
            if stop() {
                return None;
            }
            for d in ts.rel.fanins([ts.next(v.lit()).var()]) {
                counts[usize::from(d)] += 1;
            }
        }
        let mut inputs = ts.input.clone();
        inputs.sort_by_key(|v| std::cmp::Reverse(counts[usize::from(*v)]));
        if inputs.len() < 3 || counts[usize::from(inputs[0])] * 2 < ts.latch.len() {
            return None;
        }
        let mut conditions: Vec<_> = inputs.iter().take(3).map(|v| v.lit()).collect();
        let controls = conditions.clone();
        let mut phase = vec![];
        let mut check = cadical::CaDiCaL::new();
        ts.load_trans(&mut check, true);
        for &l in &conditions {
            check.add_clause(&[!l]);
        }
        let mut keep = Vec::new();
        for v in ts.latch.clone() {
            if stop() || conditions.len() > 32 {
                return None;
            }
            let l = v.lit();
            let next = ts.next(l);
            // Forget direct input histories and reset flags. They still
            // participate in the combinational logic of each frame.
            if next.var().is_constant() || ts.input.contains(&next.var()) {
                continue;
            }
            keep.push(v);
            if check.solve_limited(&[l, !next], 2000) != Some(false)
                || check.solve_limited(&[!l, next], 2000) != Some(false)
            {
                phase.push(l);
                conditions.push(ts.rel.new_xor(l, next));
            }
        }
        let sample = ts.rel.new_or(conditions);
        Some(Self {
            ts,
            keep,
            sample,
            depth,
            phase,
            controls,
        })
    }

    fn at(&self, l: Lit, k: usize) -> Lit {
        if l.var().is_constant() {
            l
        } else {
            Var::new(k * self.ts.rel.num_var() + usize::from(l.var()))
                .lit()
                .not_if(!l.polarity())
        }
    }

    // Bits which sometimes change during a nominal stall may be a
    // counter. Check the guessed order, and any associated input values,
    // on one arbitrary legal sampled transition. No reachability, range
    // or clock assumptions enter these SAT checks.
    fn stages(&self, stop: &impl Fn() -> bool) -> Option<Vec<Vec<Lit>>> {
        if self.phase.is_empty()
            || self.phase.len() > 8
            || self
                .phase
                .iter()
                .any(|l| self.ts.init(l.var()) != Some(Lit::FALSE))
        {
            return None;
        }
        let mut solver = cadical::CaDiCaL::new();
        self.ts.load_trans(&mut solver, true);
        solver.add_clause(&[self.sample]);
        let n = self.phase.len();
        let mut stages: Vec<Vec<Lit>> = (0..self.depth.min(1 << n))
            .map(|v| {
                self.phase
                    .iter()
                    .enumerate()
                    .map(|(i, &l)| l.not_if(v >> (n - 1 - i) & 1 == 0))
                    .collect()
            })
            .collect();
        for i in 1..stages.len() {
            if stop() {
                return None;
            }
            let mut a: Vec<_> = stages[i].iter().map(|&l| self.ts.next(l)).collect();
            if solver.solve_limited(&a, 2000) != Some(true) {
                return None;
            }
            let controls: Vec<_> = self
                .controls
                .iter()
                .filter_map(|l| solver.sat_value_lit(l.var()))
                .collect();
            // A nonzero phase must be entered from its predecessor.
            // A control value is optional and used only if forced.
            for j in 0..n {
                a.push(!stages[i - 1][j]);
                if solver.solve_limited(&a, 2000) != Some(false) {
                    return None;
                }
                a.pop();
            }
            for l in controls {
                a.push(!l);
                if solver.solve_limited(&a, 2000) == Some(false) {
                    stages[i - 1].push(l);
                }
                a.pop();
            }
        }
        Some(stages)
    }

    fn check_history(&self, stages: Option<&[Vec<Lit>]>, stop: &impl Fn() -> bool) -> Option<bool> {
        if let Some(stages) = stages {
            let mut solver = cadical::CaDiCaL::new();
            self.encode(&mut solver, stages, stop)?;
            for stage in stages.iter().rev() {
                if stop() {
                    return None;
                }
                let mut a: Vec<_> = stage[..self.phase.len()]
                    .iter()
                    .map(|&l| self.at(l, self.depth))
                    .collect();
                if solver.solve_limited(&a, 90000)? {
                    return Some(false);
                }
                for l in &mut a {
                    *l = !*l;
                }
                solver.add_clause(&a);
            }
            // States outside the guessed range are still possible.
            if stop() {
                return None;
            }
            return solver.solve_limited(&[], 90000).map(|sat| !sat);
        }
        let mut solver = kissat::Kissat::new();
        self.encode(&mut solver, &[], stop)?;
        solver.solve_bounded(1_000_000, stop).map(|sat| !sat)
    }

    // Active frames form a suffix. With fewer than depth samples,
    // the first active frame must agree with init on the projection.
    // With a full history it may be arbitrary. A real counterexample
    // would satisfy this query by taking its last depth samples.
    fn encode(
        &self,
        solver: &mut impl Satif,
        stages: &[Vec<Lit>],
        stop: &impl Fn() -> bool,
    ) -> Option<()> {
        if stop() {
            return None;
        }
        let ts = &self.ts;
        // Eliminate internal gates once, before copying the frame into every
        // history slot. Preserve all frame interfaces plus the derived sample
        // condition. The certificate still uses the original definitions.
        let reduced;
        let rel = if stages.is_empty() {
            &ts.rel
        } else {
            reduced = ts.simplified_relation([self.sample]);
            &reduced
        };
        solver.new_var_to(Var::new(ts.rel.num_var() * (self.depth + 1)));
        solver.add_clause(&[Lit::TRUE]);
        // Share a single guard across all consequences of a final phase.
        // A matching phase forces its guard. All guards may be false for
        // phases outside the split, which the final query must still cover.
        let mut guards = Vec::with_capacity(stages.len());
        let mut clause = Vec::new();
        for stage in stages {
            let guard = solver.new_var().lit();
            guards.push(guard);
            clause.clear();
            clause.extend(
                stage[..self.phase.len()]
                    .iter()
                    .map(|&l| !self.at(l, self.depth)),
            );
            clause.push(guard);
            solver.add_clause(&clause);
        }
        // Build from the bad output backwards, exposing the mandatory
        // suffix before optional samples and their initial conditions.
        let mut younger = Lit::TRUE;
        for k in (0..=self.depth).rev() {
            if stop() {
                return None;
            }
            let at = |l| self.at(l, k);
            let on = if k == self.depth {
                Lit::TRUE
            } else {
                solver.new_var().lit()
            };
            if k < self.depth {
                solver.add_clause(&[!on, younger]);
            }
            younger = on;
            for l in ts.constraint() {
                solver.add_clause(&[!on, at(l)]);
            }
            for c in rel.clause() {
                clause.clear();
                clause.extend(c.iter().copied().map(at));
                solver.add_clause(&clause);
            }
            if k == self.depth {
                solver.add_clause(&[at(ts.bad[0])]);
                continue;
            }
            solver.add_clause(&[!on, at(self.sample)]);
            for &v in &self.keep {
                let a = at(ts.next(v.lit()));
                let b = self.at(v.lit(), k + 1);
                solver.add_clause(&[!on, !a, b]);
                solver.add_clause(&[!on, a, !b]);
                if let Some(i) = ts.init(v) {
                    solver.add_clause(&[on, b.not_if(!i.try_constant()?)]);
                }
            }
            // The projection starts at phase zero, so a final phase x
            // implies at least x active samples. The verified predecessor
            // rule fixes the phase and forced inputs at each of those steps.
            let distance = self.depth - k;
            for (&guard, stage) in guards.iter().skip(distance).zip(stages) {
                solver.add_clause(&[!guard, on]);
                for &l in stage {
                    solver.add_clause(&[!guard, at(l)]);
                }
            }
        }
        Some(())
    }

    // History slot 1 is the most recent sample. Shift only when the
    // projected transition is recorded. At other times, the verified
    // hold condition preserves the link to the current projection.
    fn proof(&self) -> BlProof {
        let ts = &self.ts;
        let mut proof = ts.clone();
        proof.new_var_to(self.at(ts.max_var().lit(), self.depth).var());
        let mut younger = Lit::TRUE;
        // The history alone implies safety. Keep the property in the
        // safety obligation so induction only needs to prove the shift.
        let mut good = vec![];
        for k in 1..=self.depth {
            let here = |l| self.at(l, k);
            let after = |l| self.at(l, k - 1);
            for v in ts.rel.var_iter_woc() {
                let clauses: Vec<LitVec> = ts.rel[v].iter().map(|c| c.map(here)).collect();
                proof.rel.add_rel(here(v.lit()).var(), &clauses);
            }
            let active = proof.new_var().lit();
            let shifted = proof.rel.new_ite(self.sample, younger, active);
            proof.add_latch(active.var(), Some(Lit::FALSE), shifted);
            for v in ts.input().chain(ts.latch()) {
                let history = here(v.lit());
                let next = proof.rel.new_ite(self.sample, after(v.lit()), history);
                proof.add_latch(history.var(), None, next);
            }
            let mut link = vec![younger, here(self.sample)];
            link.extend(ts.constraint().map(here));
            let mut init = Vec::new();
            for &v in &self.keep {
                let x = after(v.lit());
                link.push(proof.rel.new_xnor(here(ts.next(v.lit())), x));
                if let Some(i) = ts.init(v) {
                    init.push(x.not_if(i == Lit::FALSE));
                }
            }
            let link = proof.rel.new_and(link);
            good.push(proof.rel.new_imply(active, link));
            let first = proof.rel.new_and([!active, younger]);
            let init = proof.rel.new_and(init);
            good.push(proof.rel.new_imply(first, init));
            younger = active;
        }
        proof.bad = LitVec::from(!proof.rel.new_and(good));
        BlProof::new(proof)
    }
}

// A verified counter gives the SAT solver a separate query for each
// verified counter value. Try that split before expensive
// refinement. Leave unsplit histories on the original stall schedule.
pub(super) struct Schedule {
    window: Window,
    stages: Option<Vec<Vec<Lit>>>,
}

impl Schedule {
    fn due(&self, depth: usize, generalizations: usize) -> bool {
        let split = self
            .stages
            .as_ref()
            .is_some_and(|s| s.len() == self.window.depth);
        split || depth >= if generalizations >= 1024 { 7 } else { 9 }
    }
}

impl IC3 {
    pub(super) fn sample_schedule(&self) -> Option<Schedule> {
        let ts = &self.ots;
        let n = ts.latch.len();
        if !self.cfg.adaptive
            || !(512..=4096).contains(&n)
            || ts.constraint.len() * 4 < n
            || ts.constraint.len() > n
            || ts.init.len() * 4 < 3 * n
            || ts.rel.num_var() > 32768
            || ts.bad.len() != 1
            || ts.init.values().any(|l| l.try_constant().is_none())
        {
            return None;
        }
        let stop = || self.is_interrupted();
        let w = Window::discover(ts.clone(), 18, &stop)?;
        let stages = w.stages(&stop);
        Some(Schedule { window: w, stages })
    }

    pub(super) fn sampled_induction(
        &self,
        depth: usize,
        pending: &mut Option<Schedule>,
    ) -> Option<BlProof> {
        if !pending.as_ref()?.due(depth, self.statistic.num_mic) {
            return None;
        }
        let Schedule { window: w, stages } = pending.take()?;
        if !w.check_history(stages.as_deref(), &|| self.is_interrupted())? {
            return None;
        }
        log::info!(
            "IC3 excluded errors with {} sampled transitions on {} registers",
            w.depth,
            w.keep.len()
        );
        Some(w.proof())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::transys::unroll::TransysUnroll;

    impl Window {
        fn excludes_bad(&self, stop: &impl Fn() -> bool) -> Option<bool> {
            self.check_history(self.stages(stop).as_deref(), stop)
        }
    }

    fn pipeline(pulse: bool) -> Transys {
        let mut ts = Transys::new();
        for _ in 0..3 {
            let i = ts.new_var();
            ts.add_input(i);
        }
        let clock = ts.rel.new_or(ts.input.iter().map(|v| v.lit()));
        let a = ts.new_var();
        let b = ts.new_var();
        let history = ts.new_var();
        let next = ts.rel.new_and([!clock, a.lit()]);
        ts.add_latch(a, Some(Lit::constant(pulse)), next);
        let next = ts.rel.new_ite(clock, a.lit(), b.lit());
        ts.add_latch(b, Some(Lit::FALSE), next);
        ts.add_latch(history, Some(Lit::FALSE), ts.input[0].lit());
        ts.bad.push(b.lit());
        ts
    }

    #[test]
    fn phase_split_keeps_resets_and_uncovered_values() {
        let mut ts = Transys::new();
        let input = ts.new_var();
        ts.add_input(input);
        let hi = ts.new_var();
        let lo = ts.new_var();
        let next_hi = ts.rel.new_xor(hi.lit(), lo.lit());
        let next_hi = ts.rel.new_and([input.lit(), next_hi]);
        let next_lo = ts.rel.new_and([input.lit(), !lo.lit()]);
        ts.add_latch(hi, Some(Lit::FALSE), next_hi);
        ts.add_latch(lo, Some(Lit::FALSE), next_lo);
        ts.bad.push(ts.rel.new_and([hi.lit(), lo.lit()]));
        let w = Window {
            ts,
            keep: vec![hi, lo],
            phase: vec![hi.lit(), lo.lit()],
            controls: vec![input.lit()],
            sample: Lit::TRUE,
            depth: 3,
        };
        let stages = w.stages(&|| false).unwrap();
        assert_eq!(stages.len(), 3);
        let mut schedule = Schedule {
            window: w,
            stages: Some(stages.clone()),
        };
        assert!(schedule.due(1, 0));
        schedule.stages.as_mut().unwrap().pop();
        assert!(!schedule.due(1, 0));
        schedule.stages = None;
        assert!(!schedule.due(6, 1024));
        assert!(schedule.due(7, 1024));
        assert!(!schedule.due(8, 1023));
        assert!(schedule.due(9, 1023));
        let mut w = schedule.window;
        assert_eq!(stages[0], vec![!hi.lit(), !lo.lit(), input.lit()]);
        // All three enumerated phases are safe. Phase 3 is omitted from
        // that split but must be caught by the final unrestricted query.
        assert_eq!(w.excludes_bad(&|| false), Some(false));
        w.ts.bad[0] = w.ts.rel.new_and([hi.lit(), !lo.lit()]);
        assert_eq!(w.excludes_bad(&|| false), Some(false));
        w.ts.bad[0] = Lit::FALSE;
        assert_eq!(w.excludes_bad(&|| false), Some(true));
        w.phase.reverse();
        assert!(w.stages(&|| false).is_none());
        assert_eq!(w.excludes_bad(&|| false), Some(true));
        w.phase.reverse();
        w.ts.add_init(lo, Lit::TRUE);
        assert!(w.stages(&|| false).is_none());
    }

    #[test]
    fn split_preserves_derived_sample_and_the_unsplit_history() {
        let mut ts = Transys::new();
        let a = ts.new_var();
        let b = ts.new_var();
        ts.add_input(a);
        ts.add_input(b);
        ts.constraint.push(!b.lit());
        let sample = ts.rel.new_xor(a.lit(), b.lit());
        let phase = ts.new_var();
        let stale = ts.new_var();
        let toggle = ts.rel.new_xor(phase.lit(), sample);
        let hold = ts.rel.new_and([stale.lit(), !sample]);
        ts.add_latch(phase, Some(Lit::FALSE), toggle);
        ts.add_latch(stale, Some(Lit::FALSE), hold);
        ts.bad.push(Lit::FALSE);
        let mut w = Window {
            ts,
            keep: vec![phase, stale],
            phase: vec![phase.lit()],
            controls: vec![a.lit(), b.lit()],
            sample,
            depth: 2,
        };
        let stop = || false;
        let stages = w.stages(&stop).unwrap();
        assert_eq!(stages[0], [!phase.lit(), a.lit(), !b.lit()]);
        // Even from an arbitrary state, a sampled step clears stale.
        // Without the sample definition a stuttering history could retain it.
        for p in [false, true] {
            for data in [false, true] {
                w.ts.bad[0] =
                    w.ts.rel
                        .new_and([phase.lit().not_if(!p), stale.lit().not_if(!data)]);
                assert_eq!(w.check_history(None, &stop), Some(data));
                assert_eq!(w.check_history(Some(&stages), &stop), Some(data));
            }
        }
    }

    #[test]
    fn arbitrary_history_and_every_shorter_prefix_are_required() {
        let stop = || false;
        let ts = pipeline(false);
        assert!(Window::discover(ts.clone(), 2, &|| true).is_none());
        let short = Window::discover(ts.clone(), 1, &stop).unwrap();
        assert_eq!(short.excludes_bad(&stop), Some(false));
        let w = Window::discover(ts, 2, &stop).unwrap();
        assert_eq!(w.keep.len(), 2);
        assert_eq!(w.excludes_bad(&|| true), None);
        assert_eq!(w.excludes_bad(&stop), Some(true));
        let proof = w.proof();
        let mut u = TransysUnroll::new(&proof.proof);
        u.unroll_to(1);
        let mut s = cadical::CaDiCaL::new();
        for k in 0..=1 {
            u.load_trans(&mut s, k, true);
        }
        let bad = proof.bad[0];
        assert!(!s.solve(&[!bad, w.ts.bad[0]]));
        assert!(!s.solve(&[!bad, u.lit_next(bad, 1)]));
        proof.load_init(&mut s);
        assert!(!s.solve(&[bad]));
        // The error disappears after the second tick. Testing only the
        // arbitrary-state suffix would miss the first-tick error.
        let w = Window::discover(pipeline(true), 2, &stop).unwrap();
        assert_eq!(w.excludes_bad(&stop), Some(false));
    }

    #[test]
    fn monitor_values_are_free_and_unexpected_changes_force_a_sample() {
        let mut ts = pipeline(false);
        ts.bad[0] = ts.latch[2].lit();
        let w = Window::discover(ts.clone(), 2, &|| false).unwrap();
        assert_eq!(w.excludes_bad(&|| false), Some(false));
        let q = ts.new_var();
        ts.add_latch(q, Some(Lit::FALSE), !q.lit());
        ts.bad[0] = q.lit();
        let w = Window::discover(ts, 2, &|| false).unwrap();
        let mut s = cadical::CaDiCaL::new();
        w.ts.load_trans(&mut s, true);
        assert!(!s.solve(&[!w.sample]));
        assert_eq!(w.excludes_bad(&|| false), Some(false));
    }
}
