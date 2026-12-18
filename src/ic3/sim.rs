//! Look for concrete counterexamples in 64 trajectories at once. The simulation
//! is only a proposal mechanism. Replay checks every clause on the original TS.
use super::{IC3, search::TraceSearch};
use crate::{
    BlCex,
    transys::{Transys, TransysIf},
};
use logicrs::{Lit, Var};
use rand::{RngExt, SeedableRng, rngs::SmallRng};
use std::ops::{BitOrAssign, Not};

pub(super) type Gate<'a> = (Var, &'a [Lit]);

pub(super) fn read<T: Copy + Not<Output = T>>(values: &[T], lit: Lit) -> T {
    let bits = values[usize::from(lit.var())];
    if lit.polarity() { bits } else { !bits }
}

// The last literal defines the output. Positive clauses force a one when
// their other literals are all false. Leave unconstrained values at zero.
pub(super) fn evaluate<T: Copy + Default + BitOrAssign + Not<Output = T>>(
    gates: &[Gate<'_>],
    values: &mut [T],
) {
    let mut prev = Var::CONST;
    for &(var, clause) in gates {
        let mut inputs = T::default();
        for &lit in clause {
            inputs |= read(values, lit);
        }
        let dst = &mut values[usize::from(var)];
        if prev != var {
            *dst = !inputs;
            prev = var;
        } else {
            *dst |= !inputs;
        }
    }
}

pub(super) struct Simulation<'a> {
    ts: &'a Transys,
    control: Vec<Gate<'a>>,
    rest: Vec<Gate<'a>>,
    control_inputs: Vec<Var>,
    cone: Vec<bool>,
    next: Vec<Lit>,
}

impl<'a> Simulation<'a> {
    pub(super) fn new(ts: &'a Transys) -> Self {
        // Only re-evaluate the combinational cone of the constraints when
        // replacing illegal input vectors. The state is held fixed.
        let mut cone = vec![false; ts.rel.num_var()];
        let mut stack: Vec<_> = ts.constraint().map(|l| l.var()).collect();
        while let Some(v) = stack.pop() {
            if !std::mem::replace(&mut cone[usize::from(v)], true) {
                stack.extend(ts.rel.dep(v));
            }
        }
        let control_inputs = ts.input().filter(|&v| cone[usize::from(v)]).collect();
        let mut control = Vec::new();
        let mut rest = Vec::new();
        for (v, clauses) in ts.rel.iter().skip(1) {
            let dst = if cone[usize::from(v)] {
                &mut control
            } else {
                &mut rest
            };
            for c in clauses {
                if let Some((&output, inputs)) = c.as_slice().split_last()
                    && output.polarity()
                {
                    dst.push((v, inputs));
                }
            }
        }
        let next = ts.latch().map(|v| ts.next(v.lit())).collect();
        Self {
            ts,
            control,
            rest,
            control_inputs,
            cone,
            next,
        }
    }

    // A constraint on today's registers may forbid almost every random
    // input from yesterday. Evaluate those constraints with the proposed
    // next values before spending a full simulation step on any lane.
    fn lookahead(
        &self,
        initial: &[u64],
        rng: &mut SmallRng,
        mut stopped: impl FnMut() -> bool,
    ) -> Option<BlCex> {
        let ts = self.ts;
        if self.control.len() > 256 || ts.constraint.len() > 32 {
            return None;
        }
        // Mark state-only gates in topological order. Only these
        // constraints can be evaluated without guessing another input.
        let mut state_only = vec![false; ts.rel.num_var()];
        state_only[0] = true;
        for v in ts.latch() {
            state_only[usize::from(v)] = true;
        }
        for &(v, _) in &self.control {
            state_only[usize::from(v)] = ts.rel.dep(v).iter().all(|&x| state_only[usize::from(x)]);
        }
        let guards = ts
            .constraint()
            .filter(|c| state_only[usize::from(c.var())])
            .collect::<Vec<_>>();
        if guards.is_empty() {
            return None;
        }
        let mut stack: Vec<_> = guards.iter().map(|c| c.var()).collect();
        let mut needed = vec![false; ts.rel.num_var()];
        while let Some(v) = stack.pop() {
            if !std::mem::replace(&mut needed[usize::from(v)], true) {
                stack.extend(ts.rel.dep(v));
            }
        }
        let guards_logic = self
            .control
            .iter()
            .copied()
            .filter(|&(v, _)| needed[usize::from(v)])
            .collect::<Vec<_>>();
        let updates = ts
            .latch()
            .filter(|&v| needed[usize::from(v)])
            .map(|v| (usize::from(v), ts.next(v.lit())))
            .collect::<Vec<_>>();
        // Include the fan-in of the next-state assignments feeding
        // these guards. Stop if this would pull in a wide datapath.
        let mut cone = self.cone.clone();
        stack.extend(updates.iter().map(|(_, x)| x.var()));
        let mut budget = 1024usize;
        while let Some(v) = stack.pop() {
            if !std::mem::replace(&mut cone[usize::from(v)], true) {
                budget = budget.checked_sub(1)?;
                stack.extend(ts.rel.dep(v));
            }
        }
        let inputs = ts
            .input()
            .filter(|&i| cone[usize::from(i)])
            .collect::<Vec<_>>();
        if inputs.len() <= self.control_inputs.len() || inputs.len() > 128 {
            return None;
        }
        let extra = self
            .rest
            .iter()
            .copied()
            .filter(|&(v, _)| cone[usize::from(v)])
            .collect::<Vec<_>>();
        let mut state = initial.to_vec();
        let mut values = vec![0; ts.rel.num_var()];
        let mut future = vec![0; ts.rel.num_var()];
        let mut history = Vec::new();
        let mut alive = u64::MAX;
        for _ in 0..32 {
            for (&v, &x) in ts.latch.iter().zip(&state) {
                values[usize::from(v)] = x;
            }
            for i in ts.input() {
                values[usize::from(i)] = rng.random();
            }
            let mut retry = alive;
            // Keep sampling cheap by leaving the datapath untouched.
            // Mix sparse values with uniform values so that a large
            // don't-care region doesn't crowd out sparse control codes.
            for attempt in 0usize..4096 {
                if attempt.is_multiple_of(256) && stopped() {
                    return None;
                }
                if attempt != 0 {
                    for &i in &inputs {
                        let word = &mut values[usize::from(i)];
                        let mut fresh = rng.random::<u64>();
                        if !attempt.is_multiple_of(4) {
                            fresh &= rng.random::<u64>();
                        }
                        *word = (*word & !retry) | (fresh & retry);
                    }
                }
                evaluate(&self.control, &mut values);
                evaluate(&extra, &mut values);
                for &(index, next) in &updates {
                    future[index] = read(&values, next);
                }
                evaluate(&guards_logic, &mut future);
                let valid = guards
                    .iter()
                    .fold(self.valid(&values), |mask, &c| mask & read(&future, c));
                retry = alive & !valid;
                if retry == 0 {
                    break;
                }
            }
            alive &= !retry;
            if alive == 0 {
                return None;
            }
            evaluate(&self.rest, &mut values);
            history.push(ts.input().map(|v| values[usize::from(v)]).collect());
            let hit = alive & read(&values, ts.bad[0]);
            if hit != 0 {
                return self.replay(initial, &history, 1 << hit.trailing_zeros());
            }
            for (word, &next) in state.iter_mut().zip(&self.next) {
                *word = read(&values, next);
            }
        }
        None
    }

    fn valid(&self, values: &[u64]) -> u64 {
        self.ts
            .constraint()
            .fold(!0, |mask, c| mask & read(values, c))
    }

    pub(super) fn evaluate_all(&self, values: &mut [u64]) {
        evaluate(&self.control, values);
        evaluate(&self.rest, values);
    }

    pub(super) fn replay(&self, initial: &[u64], history: &[Vec<u64>], lane: u64) -> Option<BlCex> {
        let mut trace = BlCex::new();
        let mut values = vec![0; self.ts.rel.num_var()];
        let mut state = initial.to_vec();
        for input in history {
            for (&v, &word) in self
                .ts
                .latch
                .iter()
                .zip(&state)
                .chain(self.ts.input.iter().zip(input))
            {
                values[usize::from(v)] = word;
            }
            self.evaluate_all(&mut values);
            let bit = |l| read(&values, l) & lane != 0;
            let assignment = |v: Var| v.lit().not_if(!bit(v.lit()));
            trace.state.push(self.ts.latch().map(assignment).collect());
            trace.input.push(self.ts.input().map(assignment).collect());
            if bit(self.ts.bad[0]) {
                return (trace.replay_complete(self.ts, true) == Some(0)).then_some(trace);
            }
            for (word, &next) in state.iter_mut().zip(&self.next) {
                *word = read(&values, next);
            }
        }
        None
    }
}

// Each of the 64 lanes encodes a different six-bit value. The low
// bits give the first control word and the remaining bits the second.
fn control_mask(bit: usize) -> u64 {
    debug_assert!(bit < 6);
    u64::MAX / ((1u64 << (1 << bit)) + 1)
}

#[cfg(test)]
#[test]
fn cover_all_control_pairs() {
    let mut seen = [false; 64];
    for lane in 0..64 {
        let pair = (0..6).fold(0, |x, bit| {
            x | (((control_mask(bit) >> lane) as usize & 1) << bit)
        });
        seen[pair] = true;
    }
    assert!(seen.into_iter().all(|present| present));
}

impl<F: Fn() -> bool> TraceSearch<'_, F> {
    pub(super) fn simulate_cex(&self) -> Option<BlCex> {
        let ts = self.ts;
        if !self.cfg.adaptive
            || ts.constraint.is_empty()
            || ts.latch.len() < 64
            || ts.init.values().any(|lit| lit.try_constant().is_none())
        {
            return None;
        }
        let sim = Simulation::new(ts);
        let deep = sim.control_inputs.len() <= 16
            && sim.control.len() <= 128
            && ts.input.len() * 4 < ts.latch.len();
        // Up to three control inputs give at most 64 ordered pairs of
        // valuations. Cover each pair once across the lanes, switching
        // controls immediately after the data pulse.
        let paired = deep && sim.control_inputs.len() <= 3;
        let mut rng = SmallRng::seed_from_u64(self.cfg.rseed);
        let mut values = vec![0; ts.rel.num_var()];
        let initial: Vec<_> = ts
            .latch()
            .map(|v| {
                ts.init(v)
                    .map_or_else(|| rng.random::<u64>(), |l| read(&values, l))
            })
            .collect();
        let mut history = Vec::new();
        // A single constrained input has very few distinct schedules.
        // Keep the initial mixed run and avoid repeated pulse sweeps.
        let trials = if deep && sim.control_inputs.len() >= 2 {
            10
        } else {
            1
        };
        for trial in 0..trials {
            history.clear();
            let mut state = initial.clone();
            let mut alive = !0u64;
            for k in 0usize..if deep { 576 } else { 4 } {
                if (self.interrupted)() {
                    return None;
                }
                for (&v, &b) in ts.latch.iter().zip(&state) {
                    values[usize::from(v)] = b;
                }
                // Mix stable control signals, changes at geometric intervals
                // and fresh random inputs. Delay data bursts on later trials.
                let change = if k < 3 || !deep {
                    !0u64
                } else if k.is_power_of_two() || (k - 1).is_power_of_two() {
                    !0u64 << 32
                } else {
                    !0u64 << 56
                };
                for (index, i) in ts.input().enumerate() {
                    let word = &mut values[usize::from(i)];
                    let burst = 1 << trial;
                    *word = if sim.cone[usize::from(i)] {
                        (*word & !change) | (rng.random::<u64>() & change)
                    } else if trial == 0 || k > burst {
                        rng.random()
                    } else if k == burst {
                        // Distinguish aligned input buses at every power-of-two
                        // spacing. A uniform pulse can hide a data mismatch.
                        if paired && index.count_ones().is_multiple_of(2) {
                            0
                        } else {
                            !0
                        }
                    } else {
                        0
                    };
                }
                // With few control bits there is no second trial. Reserve
                // eight lanes for an all-zero prefix and a one-cycle data
                // pulse at each of the first eight time steps.
                if deep && trial == 0 && sim.control_inputs.len() < 2 && k < 8 {
                    for i in ts.input().filter(|&v| !sim.cone[usize::from(v)]) {
                        let word = &mut values[usize::from(i)];
                        *word = (*word & !0xff) | (1 << k);
                    }
                }
                if paired && trial > 0 && k > 0 {
                    let burst = 1 << trial;
                    for (j, &v) in sim.control_inputs.iter().enumerate() {
                        let bit = j + usize::from(k > burst) * sim.control_inputs.len();
                        values[usize::from(v)] = control_mask(bit);
                    }
                }
                let retries = if deep { 64 } else { 2 };
                for attempt in 1..=retries {
                    evaluate(&sim.control, &mut values);
                    let invalid = alive & !sim.valid(&values);
                    if invalid == 0 || attempt == retries || sim.control_inputs.is_empty() {
                        alive &= !invalid;
                        break;
                    }
                    for &i in &sim.control_inputs {
                        let word = &mut values[usize::from(i)];
                        *word = (*word & !invalid) | (rng.random::<u64>() & invalid);
                    }
                }
                if alive == 0 {
                    break;
                }
                evaluate(&sim.rest, &mut values);
                history.push(ts.input().map(|v| values[usize::from(v)]).collect());
                let hit = alive & read(&values, ts.bad[0]);
                if hit != 0 {
                    return sim.replay(&initial, &history, 1 << hit.trailing_zeros());
                }
                for (word, &next) in state.iter_mut().zip(&sim.next) {
                    *word = read(&values, next);
                }
            }
        }
        sim.lookahead(&initial, &mut rng, &self.interrupted)
    }
}

// A long chain of zero-initialized registers feeding one monitor can
// record the last N values of a signal. Try to keep its driver high for
// N steps. This is just a score, not an assumption about the property.
fn shift_monitor(ts: &Transys) -> Option<(Lit, usize)> {
    let cone = ts.rel.fanins([ts.bad[0].var()]);
    for monitor in ts.latch().filter(|v| cone.contains(v)) {
        let root = ts.next(monitor.lit());
        let support = ts.rel.fanins([root.var()]);
        let stages: Vec<_> = ts.latch().filter(|v| support.contains(v)).collect();
        if !(32..=512).contains(&stages.len())
            || stages.iter().any(|&v| ts.init(v) != Some(Lit::FALSE))
        {
            continue;
        }
        let mut heads = stages
            .iter()
            .map(|v| ts.next(v.lit()))
            .filter(|l| !support.contains(&l.var()));
        if let Some(driver) = heads.next()
            && heads.next().is_none()
        {
            return Some((driver, stages.len()));
        }
    }
    None
}

impl IC3 {
    pub(super) fn search_initial_states(&self) -> Option<BlCex> {
        let ts = &self.ots;
        if !self.cfg.adaptive
            || !ts.constraint.is_empty()
            || ts.input.len() > 16
            || ts.latch.len() < 64
            || ts.init.len() * 2 > ts.latch.len()
            || ts.rel.num_var() > 32768
            || ts.init.values().any(|l| l.try_constant().is_none())
            || self.is_interrupted()
        {
            return None;
        }
        let (driver, width) = shift_monitor(ts)?;
        let sim = Simulation::new(ts);
        let mut rng = SmallRng::seed_from_u64(self.cfg.rseed);
        let mut values = vec![0u64; ts.rel.num_var()];
        let free: Vec<_> = ts
            .latch()
            .enumerate()
            .filter_map(|(i, v)| ts.init(v).is_none().then_some(i))
            .collect();
        let mut best: Vec<_> = ts
            .latch()
            .map(|v| ts.init(v).map_or(0, |l| read(&values, l)))
            .collect();
        let mut record = 0;
        let mut history = Vec::new();
        let mut budget = 50000usize;
        for round in 0..512 {
            let mut trial = best.clone();
            if round % 80 == 0 {
                record = 0;
                for &i in &free {
                    trial[i] = rng.random();
                }
            } else {
                // Each group of eight lanes flips a progressively smaller
                // fraction of the free initial registers.
                for &i in &free {
                    let mut mask = rng.random::<u64>() & rng.random::<u64>();
                    for k in 0..7 {
                        mask &= rng.random::<u64>() | ((1u64 << (k * 8)) - 1);
                    }
                    trial[i] ^= mask;
                }
            }
            let mut state = trial.clone();
            let mut alive = u64::MAX;
            history.clear();
            for k in 0..=width + 1 {
                if self.is_interrupted() {
                    return None;
                }
                budget = budget.checked_sub(1)?;
                for (&v, &x) in ts.latch.iter().zip(&state) {
                    values[usize::from(v)] = x;
                }
                for i in ts.input() {
                    values[usize::from(i)] = if round / 80 % 2 == 0 { 0 } else { rng.random() };
                }
                evaluate(&sim.rest, &mut values);
                history.push(ts.input().map(|i| values[usize::from(i)]).collect());
                let hit = read(&values, ts.bad[0]);
                if hit != 0 {
                    return sim.replay(&trial, &history, 1 << hit.trailing_zeros());
                }
                if k < width {
                    let keep = alive & read(&values, driver);
                    if keep == 0 {
                        // Save a longest surviving lane, sometimes moving
                        // to an equally good point to escape a plateau.
                        if k > record || k == record && rng.random_ratio(1, 5) {
                            let bit = alive.trailing_zeros();
                            for (&x, y) in trial.iter().zip(&mut best) {
                                *y = 0u64.wrapping_sub((x >> bit) & 1);
                            }
                            record = k;
                        }
                        break;
                    }
                    alive = keep;
                }
                for (word, &next) in state.iter_mut().zip(&sim.next) {
                    *word = read(&values, next);
                }
            }
        }
        None
    }
}

#[cfg(test)]
#[test]
fn search_free_bits_for_a_long_run_then_replay() {
    use crate::ic3::IC3Config;
    let mut ts = Transys::new();
    let mut free = vec![];
    for _ in 0..40 {
        let v = ts.new_var();
        ts.add_latch(v, None, v.lit());
        free.push(v.lit());
    }
    let driver = ts.rel.new_and(free[..4].iter().copied());
    let mut stages = vec![];
    let mut next = driver;
    for _ in 0..32 {
        let v = ts.new_var();
        ts.add_latch(v, Some(Lit::FALSE), next);
        stages.push(v.lit());
        next = v.lit();
    }
    let monitor = ts.new_var();
    let full = ts.rel.new_and(stages.iter().copied());
    ts.add_latch(monitor, Some(Lit::FALSE), full);
    ts.bad.push(monitor.lit());
    assert_eq!(shift_monitor(&ts), Some((driver, 32)));
    let engine = IC3::new(IC3Config::default(), ts.clone(), Default::default());
    let trace = engine.search_initial_states().unwrap();
    assert_eq!(trace.len(), 34);
    assert_eq!(trace.replay_complete(&ts, true), Some(0));
    ts.next.insert(stages[1].var(), free[0]);
    assert_eq!(shift_monitor(&ts), None);
}

#[cfg(test)]
#[test]
fn sample_inputs_for_delayed_constraints() {
    let mut ts = Transys::new();
    let enable = ts.new_var();
    ts.add_input(enable);
    ts.constraint.push(enable.lit());
    let inputs = (0..8)
        .map(|_| {
            let i = ts.new_var();
            ts.add_input(i);
            i.lit()
        })
        .collect::<Vec<_>>();
    let high = ts.rel.new_and(inputs[..4].iter().copied());
    let low = ts.rel.new_and(inputs[4..].iter().map(|&x| !x));
    let a = ts.new_var();
    let b = ts.new_var();
    ts.add_latch(a, Some(Lit::TRUE), high);
    ts.add_latch(b, Some(Lit::FALSE), !low);
    let guard = ts.rel.new_and([a.lit(), !b.lit()]);
    ts.constraint.push(guard);
    let mut last = enable.lit();
    for _ in 0..12 {
        let stage = ts.new_var();
        ts.add_latch(stage, Some(Lit::FALSE), last);
        last = stage.lit();
    }
    ts.bad.push(last);
    let mut initial = vec![0; ts.latch.len()];
    initial[0] = !0;
    let mut rng = SmallRng::seed_from_u64(29);
    let sim = Simulation::new(&ts);
    let trace = sim.lookahead(&initial, &mut rng, || false).unwrap();
    assert_eq!(trace.len(), 13);
    assert_eq!(trace.replay_complete(&ts, true), Some(0));
    assert!(sim.lookahead(&initial, &mut rng, || true).is_none());
    initial[0] = 0;
    assert!(sim.lookahead(&initial, &mut rng, || false).is_none());
}
