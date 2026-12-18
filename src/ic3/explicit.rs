//! Bounded witness search for relational encodings where inputs select the
//! next state. Treat a dense group of pairwise exclusions as one-hot control
//! and look for transitions that preserve or move one data bit. These are
//! hypotheses only. No inferred transition or exclusion enters the proof.
use super::{
    IC3,
    sim::{evaluate, read},
};
use crate::{
    BlCex,
    transys::{Transys, TransysIf},
};
use giputils::hash::GHashMap;
use logicrs::{LitVec, satif::Satif};
use std::collections::BTreeSet;

mod closure;
mod matching;
mod projection;
mod regions;
pub(super) mod words;
use matching::Costs;

type State = (usize, u128);

#[derive(Clone, Copy)]
struct Move {
    to: usize,
    set: u128,
    clear: u128,
    flip: u128,
}

struct Encoding {
    input_order: Vec<usize>,
    control: Vec<usize>,
    data: Vec<usize>,
    forward: Vec<Vec<Move>>,
    backward: Vec<Vec<Move>>,
}

fn bits(mut mask: u128) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if mask == 0 {
            return None;
        }
        let i = mask.trailing_zeros();
        mask &= mask - 1;
        Some(i as usize)
    })
}

// A complete successor fixes the entire input vector when the drivers
// are a permutation of the primary inputs. Return latch indices in input
// order. Removing entries also rejects a missing or repeated driver.
pub(super) fn direct_inputs(ts: &Transys) -> Option<Vec<usize>> {
    let n = ts.latch.len();
    if !(12..=384).contains(&n)
        || ts.constraint.len() < 4 * n
        || ts.input.len() != n
        || ts.rel.num_var() > 50000
    {
        return None;
    }
    let mut drivers: GHashMap<_, _> = ts
        .latch()
        .enumerate()
        .map(|(i, v)| (ts.next(v.lit()), i))
        .collect();
    ts.input().map(|v| drivers.remove(&v.lit())).collect()
}

impl Encoding {
    fn infer(ts: &Transys) -> Option<Self> {
        let input_order = direct_inputs(ts)?;
        let n = ts.latch.len();
        // Low bit distinguishes a next-state input from its current latch.
        let mut support = vec![Vec::new(); ts.rel.num_var()];
        let mut vars = Vec::new();
        for (i, l) in ts.latch().enumerate() {
            let next = ts.next(l.lit());
            let a = usize::from(l);
            let b = usize::from(next.var());
            support[a].push(2 * i);
            support[b].push(2 * i + 1);
            vars.push((a, b));
        }
        for (v, _) in ts.rel.iter() {
            let idx = usize::from(v);
            let mut deps = std::mem::take(&mut support[idx]);
            for d in ts.rel.dep(v) {
                deps.extend_from_slice(&support[usize::from(*d)]);
            }
            deps.sort_unstable();
            deps.dedup();
            support[idx] = deps;
        }
        let mut pairs = Vec::new();
        let mut degree = vec![0; n];
        for l in ts.constraint() {
            if let &[x, y] = support[usize::from(l.var())].as_slice()
                && x % 2 == 0
                && y % 2 == 0
            {
                pairs.push((x / 2, y / 2));
                degree[x / 2] += 1;
                degree[y / 2] += 1;
            }
        }
        let control_bit = |i: usize| degree[i] > n / 4;
        let (control, data): (Vec<_>, Vec<_>) = (0..n).partition(|&i| control_bit(i));
        if control.len() < 4 || data.is_empty() || data.len() > 128 {
            return None;
        }
        let mut forbidden = vec![0u128; n];
        for (x, y) in pairs {
            for (i, j) in [(x, y), (y, x)] {
                if let Some(k) = data.iter().position(|&d| d == j) {
                    forbidden[i] |= 1 << k;
                }
            }
        }
        let mut edges = BTreeSet::new();
        let mut constraints = Vec::new();
        for l in ts.constraint() {
            let s = &support[usize::from(l.var())];
            if !s.iter().any(|x| x % 2 == 1) {
                continue;
            }
            constraints.push(l);
            if s.iter().all(|x| control_bit(x / 2)) {
                for &x in s.iter().filter(|&&x| x % 2 == 0) {
                    for &y in s.iter().filter(|&&y| y % 2 == 1) {
                        edges.insert((x / 2, y / 2));
                        if edges.len() > 8 * n {
                            return None;
                        }
                    }
                }
            }
        }
        // Evaluate only constraints involving next-state variables. Check
        // state-only constraints during replay, including the final step.
        let mut cone = vec![false; ts.rel.num_var()];
        let mut stack: Vec<_> = constraints.iter().map(|l| l.var()).collect();
        while let Some(v) = stack.pop() {
            if !std::mem::replace(&mut cone[usize::from(v)], true) {
                stack.extend(ts.rel.dep(v));
            }
        }
        let mut gates = Vec::new();
        for (v, clauses) in ts.rel.iter().skip(1) {
            if cone[usize::from(v)] {
                for c in clauses {
                    let (&out, args) = c.as_slice().split_last()?;
                    if out.polarity() {
                        gates.push((v, args));
                    }
                }
            }
        }
        let legal = |m: &mut [u128]| {
            evaluate(&gates, m);
            constraints.iter().fold(!0u128, |ok, &l| ok & read(m, l))
        };
        let mut words = vec![0u128; ts.rel.num_var()];
        let mut forward = vec![Vec::new(); n];
        let mut backward = forward.clone();
        let mut budget = 20_000_000usize;
        let mask = u128::MAX >> (128 - data.len());
        for (i, j) in edges {
            words[vars[i].0] = !0;
            words[vars[j].1] = !0;
            // Lane k tests whether data bit k can remain set on this edge.
            for (k, &v) in data.iter().enumerate() {
                words[vars[v].0] = 1 << k;
                words[vars[v].1] = 1 << k;
            }
            budget = budget.checked_sub(gates.len())?;
            let invalid = !legal(&mut words);
            if invalid != !0 && invalid & !mask == 0 {
                let blocked = invalid | forbidden[i] | forbidden[j];
                let mut add = |from: u128, to: u128| {
                    let flip = from | to;
                    let clear = blocked & !flip;
                    forward[i].push(Move {
                        to: j,
                        set: from,
                        clear: clear | to,
                        flip,
                    });
                    backward[j].push(Move {
                        to: i,
                        set: to,
                        clear: clear | from,
                        flip,
                    });
                };
                add(0u128, 0u128);
                // For a blocked bit, try all singleton destinations at once.
                for a in bits(blocked & !forbidden[i]) {
                    for (k, &v) in data.iter().enumerate() {
                        words[vars[v].0] = if k == a { !0 } else { 0 };
                    }
                    budget = budget.checked_sub(gates.len())?;
                    for b in bits(legal(&mut words) & !blocked & mask) {
                        add(1 << a, 1 << b);
                    }
                }
            }
            words[vars[i].0] = 0;
            words[vars[j].1] = 0;
        }
        Some(Self {
            input_order,
            control,
            data,
            forward,
            backward,
        })
    }

    fn pack(&self, values: &[bool]) -> Option<State> {
        let mut controls = self.control.iter().filter(|&&i| values[i]);
        let i = *controls.next()?;
        if controls.next().is_some() {
            return None;
        }
        let z = self
            .data
            .iter()
            .enumerate()
            .fold(0, |z, (a, &x)| z | ((values[x] as u128) << a));
        Some((i, z))
    }
}

const INF: i32 = 10000;

impl IC3 {
    pub(super) fn explicit_cex(&self) -> Option<BlCex> {
        if !self.cfg.adaptive || self.is_interrupted() {
            return None;
        }
        let ts = &self.ots;
        let enc = Encoding::infer(ts)?;
        let initial = ts
            .latch()
            .map(|v| ts.init(v)?.try_constant())
            .collect::<Option<Vec<_>>>()?;
        let start = enc.pack(&initial)?;
        if start.1.count_ones() > 32 {
            return None;
        }
        let mut goals = Vec::new();
        let mut terminal = GHashMap::default();
        let mut solver = cadical::CaDiCaL::new();
        ts.load_trans(&mut solver, true);
        solver.add_clause(&ts.bad);
        // Sample goal states. Blocking clauses belong only to this sampler.
        for _ in 0..ts.latch.len() {
            if self.is_interrupted() || solver.solve_limited(&[], 10000) != Some(true) {
                break;
            }
            let values = ts
                .latch()
                .map(|v| solver.sat_value(v.lit()))
                .collect::<Option<Vec<_>>>()?;
            let block: LitVec = ts
                .latch()
                .zip(&values)
                .map(|(v, &b)| v.lit().not_if(b))
                .collect();
            if let Some(goal) = enc.pack(&values)
                && goal.1.count_ones() == start.1.count_ones()
            {
                // Only the final state lacks a successor on the path.
                // Keep its legal input before blocking this model.
                let input = ts
                    .input()
                    .map(|v| solver.sat_value_lit(v))
                    .collect::<Option<LitVec>>()?;
                terminal.insert(goal, input);
                goals.push(goal);
            }
            solver.add_clause(&block);
        }
        drop(solver);
        if goals.is_empty() || self.is_interrupted() {
            return None;
        }
        // Use a stable seed order independent of SAT model enumeration.
        goals.sort_unstable_by(|a, b| b.cmp(a));
        let path = regions::search(&enc, start, &goals, || self.is_interrupted())?;
        let last = terminal.remove(path.last()?)?;
        self.validate_path(&enc, path, last)
    }

    // Reconstruct inputs from the decoded state path. Only a complete
    // replay on the original relation can certify the guessed moves.
    fn validate_path(&self, enc: &Encoding, path: Vec<State>, last: LitVec) -> Option<BlCex> {
        let ts = &self.ots;
        let mut trace = BlCex::new();
        for (control, data) in path {
            if self.is_interrupted() {
                return None;
            }
            let mut values = vec![false; ts.latch.len()];
            values[control] = true;
            for a in bits(data) {
                values[enc.data[a]] = true;
            }
            trace.state.push(
                ts.latch()
                    .zip(values)
                    .map(|(v, b)| v.lit().not_if(!b))
                    .collect(),
            );
        }
        for next in trace.state.iter().skip(1) {
            trace.input.push(
                ts.input()
                    .zip(&enc.input_order)
                    .map(|(v, &i)| v.lit().not_if(!next[i].polarity()))
                    .collect(),
            );
        }
        trace.input.push(last);
        (trace.replay_complete(ts, true) == Some(0)).then_some(trace)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ic3::IC3Config;
    use logicrs::{Lit, VarSymbols};

    #[test]
    fn distinct_destinations_are_required() {
        // Both sources prefer column 2. The cheaper matching sends row 0
        // to column 3 and row 1 to column 2.
        let d = vec![vec![0, 4, 1, 3], vec![4, 0, 1, 7]];
        assert_eq!(Costs::new(&d, 12, false).build(3).cost, 4);
        assert_eq!(Costs::new(&d, 4, false).build(3).cost, INF);
    }

    fn ring() -> Transys {
        let mut ts = Transys::new();
        let mut inputs = Vec::new();
        let mut states = Vec::new();
        for i in 0..13 {
            let input = ts.new_var();
            ts.add_input(input);
            let latch = ts.new_var();
            ts.add_latch(latch, Some(Lit::constant(i == 0)), input.lit());
            inputs.push(input.lit());
            states.push(latch.lit());
        }
        for i in 0..12 {
            for j in 0..i {
                let both = ts.rel.new_and([states[i], states[j]]);
                ts.constraint.push(!both);
            }
            let illegal = ts.rel.new_and([states[i], !inputs[(i + 1) % 12]]);
            ts.constraint.push(!illegal);
        }
        ts.constraint.push(!inputs[12]);
        ts.bad.push(states[5]);
        ts
    }

    #[test]
    fn direct_inputs_require_distinct_positive_drivers() {
        let mut ts = ring();
        let first = ts.latch[0];
        ts.next.insert(first, ts.input[1].lit());
        assert!(direct_inputs(&ts).is_none());
        ts.next.insert(first, !ts.input[0].lit());
        assert!(direct_inputs(&ts).is_none());
        ts.next.insert(first, first.lit());
        assert!(direct_inputs(&ts).is_none());
    }

    #[test]
    fn initial_goal_keeps_the_sampled_terminal_input() {
        let mut ts = ring();
        ts.bad[0] = ts.rel.new_and([ts.latch[0].lit(), ts.input[1].lit()]);
        let engine = IC3::new(IC3Config::default(), ts, VarSymbols::default());
        let mut trace = engine.explicit_cex().unwrap();
        assert_eq!(trace.len(), 1);
        assert_eq!(trace.replay_complete(&engine.ots, true), Some(0));
        trace.input[0][1] = !engine.ots.input[1].lit();
        assert!(trace.replay_complete(&engine.ots, true).is_none());
    }

    #[test]
    fn relational_ring_checks_paths_against_the_original_constraints() {
        let mut ts = ring();
        ts.input.rotate_left(3);
        assert_eq!(direct_inputs(&ts).unwrap()[0], 3);
        let engine = IC3::new(IC3Config::default(), ts, VarSymbols::default());
        let trace = engine.explicit_cex().unwrap();
        assert_eq!(trace.len(), 6);
        assert_eq!(trace.replay_complete(&engine.ots, true), Some(0));
        let encoding = Encoding::infer(&engine.ots).unwrap();
        assert!(
            engine
                .validate_path(
                    &encoding,
                    vec![(0, 0), (5, 0)],
                    trace.input.last().unwrap().clone()
                )
                .is_none()
        );
    }
}
