//! Look for concrete counterexamples in 64 trajectories at once. The simulation
//! is only a proposal mechanism. Replay checks every clause on the original TS.
use super::IC3;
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

    fn valid(&self, values: &[u64]) -> u64 {
        self.ts
            .constraint()
            .fold(!0, |mask, c| mask & read(values, c))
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
            evaluate(&self.control, &mut values);
            evaluate(&self.rest, &mut values);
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

impl IC3 {
    pub(super) fn simulate_cex(&self) -> Option<BlCex> {
        let ts = &self.ots;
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
                if self.is_interrupted() {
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
        None
    }
}
