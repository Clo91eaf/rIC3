//! Search for loops in a relational encoding of a safety property.
//! A saved-state monitor can hide a short loop behind a long prefix.
//! Discover the loop first, then try arming the monitor at its entry.
use super::{guided::Proposals, search::TraceSearch, sim::Simulation};
use crate::{
    BlCex,
    transys::{Transys, TransysIf},
};
use giputils::hash::GHashMap;
use logicrs::{Lit, LitVec, Var, satif::Satif};

struct Step {
    state: LitVec,
    input: Vec<u64>,
    parent: usize,
}

fn monitor(ts: &Transys) -> Option<Var> {
    // Hypothesize a sticky bit with a single external trigger.
    for v in ts.latch() {
        if ts.init(v) != Some(Lit::FALSE) {
            continue;
        }
        let next = ts.next(v.lit());
        let deps = ts.rel.dep(next.var());
        if deps.len() == 2 && deps.contains(&v) {
            let other = if deps[0] == v { deps[1] } else { deps[0] };
            if ts.input.contains(&other) {
                return Some(other);
            }
        }
    }
    None
}

// Substitute the next-state functions into state-only constraints. This
// filters dead ends without loading a second copy of a large relation.
fn successor_filter(ts: &Transys, solver: &mut impl Satif) -> Option<LitVec> {
    let mut added = false;
    let mut units = LitVec::new();
    for guard in ts.constraint() {
        let deps = ts.rel.dep(guard.var());
        if deps.is_empty() || !deps.iter().all(|v| ts.latch.contains(v)) {
            continue;
        }
        for clause in &ts.rel[guard.var()] {
            if let Some((&out, args)) = clause.as_slice().split_last()
                && out == !guard
                && args.iter().all(|l| ts.latch.contains(&l.var()))
            {
                let next: LitVec = args.iter().map(|&l| ts.next(l)).collect();
                solver.add_clause(&next);
                // Once reset becomes constant, a guard such as
                // reset OR valid can force the entire validity cone.
                let mut remaining = next.iter().copied().filter(|&l| l != Lit::FALSE);
                if let (Some(l), None) = (remaining.next(), remaining.next())
                    && l != Lit::TRUE
                {
                    units.push(l);
                }
                added = true;
            }
        }
    }
    added.then_some(units)
}

fn close_loop(
    ts: &Transys,
    path: &[Step],
    mut end: usize,
    entry: usize,
    trigger: usize,
) -> Option<BlCex> {
    let mut history = Vec::new();
    let mut armed = false;
    while end != 0 {
        let step = &path[end];
        let mut input = step.input.clone();
        if step.parent == entry {
            input[trigger] = 1;
            armed = true;
        }
        history.push(input);
        end = step.parent;
    }
    if !armed {
        return None;
    }
    history.reverse();
    history.push(vec![0; ts.input.len()]);
    let initial: Vec<_> = path[0]
        .state
        .iter()
        .map(|l| u64::from(l.polarity()))
        .collect();
    Simulation::new(ts).replay(&initial, &history, 1)
}

pub(super) fn eligible(ts: &Transys) -> bool {
    let n = ts.latch.len();
    (64..=1024).contains(&n)
        && ts.init.len() * 8 <= n
        && !ts.constraint.is_empty()
        && (33..=4 * n).contains(&ts.input.len())
        && ts.rel.num_var() <= 250_000
}

impl<F: Fn() -> bool> TraceSearch<'_, F> {
    pub(super) fn cycle_cex(&self) -> Option<BlCex> {
        let ts = self.ts;
        let n = ts.latch.len();
        if !self.cfg.adaptive || !eligible(ts) || (self.interrupted)() {
            return None;
        }
        let trigger = monitor(ts)?;
        let index = ts.input().position(|v| v == trigger)?;
        let mut wired = vec![false; ts.rel.num_var()];
        for l in ts.next.values() {
            wired[usize::from(l.var())] = true;
        }
        if index < 32
            || ts.input().take(32).any(|v| wired[usize::from(v)])
            || ts.input().filter(|&v| wired[usize::from(v)]).count() * 4 < n
        {
            return None;
        }
        let mut solver = cadical::CaDiCaL::new();
        ts.load_trans(&mut solver, true);
        let units = successor_filter(ts, &mut solver)?;
        let mut init = LitVec::new();
        for v in ts.latch() {
            if let Some(l) = ts.init(v) {
                init.push(v.lit().not_if(!l.try_constant()?));
            }
        }
        if !units.is_empty()
            && let Some(trace) = self.find_cycle(&mut solver, index, init.clone(), &units)
        {
            return Some(trace);
        }
        // Start over with a fresh visited set. Guesses must not suppress
        // any of the original SAT-based successors.
        self.find_cycle(&mut solver, index, init, &[])
    }

    fn find_cycle(
        &self,
        solver: &mut cadical::CaDiCaL,
        index: usize,
        init: LitVec,
        units: &[Lit],
    ) -> Option<BlCex> {
        let ts = self.ts;
        let trigger = ts.input[index];
        let mut proposals = (!units.is_empty()).then(|| Proposals::new(ts));
        let mut nodes = vec![Step {
            state: init,
            input: Vec::new(),
            parent: 0,
        }];
        let mut seen = GHashMap::default();
        let mut pending = vec![0];
        let mut budget = 2048usize;
        while let Some(parent) = pending.pop() {
            // Fix a small positive word and leave auxiliary inputs open.
            for word in 1u32..=if parent == 0 { 1 } else { 6 } {
                budget = budget.checked_sub(1)?;
                if (self.interrupted)() {
                    return None;
                }
                let mut a = nodes[parent].state.clone();
                a.push(!trigger.lit());
                a.extend(
                    ts.input()
                        .take(32)
                        .enumerate()
                        .map(|(i, v)| v.lit().not_if(word & (1 << (31 - i)) == 0)),
                );
                let (state, input) = if parent != 0
                    && let Some(p) = &mut proposals
                {
                    let Some(step) = p.step(&a, units) else {
                        continue;
                    };
                    step
                } else {
                    // The initial state can be partial. Let SAT complete it
                    // before trying any propagation-only transitions.
                    if !solver.solve_limited(&a, 2000)? {
                        continue;
                    }
                    if parent == 0 {
                        nodes[0].state = ts
                            .latch()
                            .map(|v| solver.sat_value_lit(v))
                            .collect::<Option<_>>()?;
                    }
                    let state: LitVec = ts
                        .latch()
                        .map(|v| Some(v.lit().not_if(!solver.sat_value(ts.next(v.lit()))?)))
                        .collect::<Option<_>>()?;
                    let input = ts
                        .input()
                        .map(|v| Some(u64::from(solver.sat_value(v.lit())?)))
                        .collect::<Option<Vec<_>>>()?;
                    (state, input)
                };
                let end = nodes.len();
                let previous = seen.get(&state).copied();
                if previous.is_none() {
                    seen.insert(state.clone(), end);
                }
                nodes.push(Step {
                    state,
                    input,
                    parent,
                });
                if let Some(entry) = previous {
                    if let Some(trace) = close_loop(ts, &nodes, end, entry, index) {
                        return Some(trace);
                    }
                    nodes.pop();
                } else {
                    pending.push(end);
                }
            }
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ic3::{IC3, IC3Config};
    use logicrs::VarSymbols;

    #[test]
    fn incomplete_loop_inputs_require_replay_and_a_fresh_sat_search() {
        let mut ts = Transys::new();
        for _ in 0..32 {
            let v = ts.new_var();
            ts.add_input(v);
        }
        let index = ts.input.len();
        let trigger = ts.new_var();
        let enable = ts.new_var();
        let x = ts.new_var();
        let y = ts.new_var();
        for v in [trigger, enable, x, y] {
            ts.add_input(v);
        }
        let saved = ts.new_var();
        let reset = ts.new_var();
        let valid = ts.new_var();
        let sticky = ts.rel.new_or([saved.lit(), trigger.lit()]);
        ts.add_latch(saved, Some(Lit::FALSE), sticky);
        ts.add_latch(reset, Some(Lit::FALSE), Lit::TRUE);
        ts.add_latch(valid, Some(Lit::TRUE), enable.lit());
        let invalid = ts.rel.new_and([reset.lit(), !valid.lit()]);
        ts.constraint.push(!invalid);
        // Neither input alone is forced, but setting both to zero while
        // the monitor is disarmed makes the proposed path illegal.
        let accepted = ts.rel.new_or([saved.lit(), x.lit(), y.lit()]);
        ts.constraint.push(accepted);
        ts.bad.push(saved.lit());
        let mut solver = cadical::CaDiCaL::new();
        ts.load_trans(&mut solver, true);
        let units = successor_filter(&ts, &mut solver).unwrap();
        assert_eq!(units.as_slice(), &[enable.lit()]);
        let init = LitVec::from_iter([!saved.lit(), !reset.lit(), valid.lit()]);
        let engine = IC3::new(IC3Config::default(), ts, VarSymbols::default());
        assert!(
            engine
                .trace_search()
                .find_cycle(&mut solver, index, init.clone(), &units)
                .is_none()
        );
        let trace = engine
            .trace_search()
            .find_cycle(&mut solver, index, init, &[])
            .unwrap();
        assert_eq!(trace.replay_complete(&engine.ots, true), Some(0));
    }

    #[test]
    fn arming_must_be_legal_in_the_original_relation() {
        for forbid in [false, true] {
            let mut ts = Transys::new();
            for _ in 0..32 {
                let v = ts.new_var();
                ts.add_input(v);
            }
            for _ in 0..64 {
                let v = ts.new_var();
                ts.add_input(v);
                let q = ts.new_var();
                ts.add_latch(q, None, v.lit());
                ts.constraint.push(!v.lit());
            }
            let trigger = ts.new_var();
            ts.add_input(trigger);
            let saved = ts.new_var();
            let next = ts.rel.new_or([saved.lit(), trigger.lit()]);
            ts.add_latch(saved, Some(Lit::FALSE), next);
            let reset = ts.new_var();
            let valid = ts.new_var();
            ts.add_latch(reset, Some(Lit::FALSE), Lit::TRUE);
            ts.add_latch(valid, Some(Lit::FALSE), Lit::TRUE);
            let invalid = ts.rel.new_and([reset.lit(), !valid.lit()]);
            ts.constraint.push(!invalid);
            if forbid {
                ts.constraint.push(!trigger.lit());
            }
            ts.bad.push(saved.lit());
            let engine = IC3::new(IC3Config::default(), ts, VarSymbols::default());
            let trace = engine.trace_search().cycle_cex();
            if forbid {
                assert!(trace.is_none());
            } else {
                assert_eq!(trace.unwrap().replay_complete(&engine.ots, true), Some(0));
            }
        }
    }
}
