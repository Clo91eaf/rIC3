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
use std::collections::{BTreeSet, BinaryHeap, hash_map::Entry};

mod closure;
mod regions;

type State = (usize, u128);
type Parents = GHashMap<State, State>;

#[derive(Clone, Copy)]
struct Move {
    to: usize,
    set: u128,
    clear: u128,
    flip: u128,
}

struct Encoding {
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

impl Encoding {
    fn infer(ts: &Transys) -> Option<Self> {
        let n = ts.latch.len();
        if !(12..=384).contains(&n)
            || ts.constraint.len() < 4 * n
            || ts.input.len() != n
            || ts.rel.num_var() > 50000
        {
            return None;
        }
        // Low bit distinguishes a next-state input from its current latch.
        let mut support = vec![Vec::new(); ts.rel.num_var()];
        let mut vars = Vec::new();
        for (i, l) in ts.latch().enumerate() {
            let next = ts.next(l.lit());
            let a = usize::from(l);
            let b = usize::from(next.var());
            if !next.polarity() || !ts.input.contains(&next.var()) || !support[b].is_empty() {
                return None;
            }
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

// Estimate remaining moves using shortest paths between data bits. Ignore
// control and guards in this estimate. A minimum-cost assignment prevents
// several set bits from competing for the same destination.
const INF: i32 = 10000;
fn distances(enc: &Encoding) -> Vec<Vec<i32>> {
    let n = enc.data.len();
    let mut dist = vec![vec![INF; n]; n];
    for (i, row) in dist.iter_mut().enumerate() {
        row[i] = 0;
    }
    for action in enc.forward.iter().flatten().filter(|a| a.flip != 0) {
        let a = action.set.trailing_zeros() as usize;
        let b = (action.set ^ action.flip).trailing_zeros() as usize;
        dist[a][b] = 1;
    }
    for k in 0..n {
        for i in 0..n {
            for j in 0..n {
                dist[i][j] = dist[i][j].min(dist[i][k] + dist[k][j]);
            }
        }
    }
    dist
}

// Hungarian algorithm. Index zero is the unmatched column.
fn assignment(dist: &[Vec<i32>], from: u128, to: u128) -> i32 {
    if from.count_ones() != to.count_ones() {
        return INF;
    }
    let rows: Vec<_> = bits(from).collect();
    let cols: Vec<_> = bits(to).collect();
    let n = rows.len();
    let (mut u, mut v, mut matched, mut prev) = (
        vec![0; n + 1],
        vec![0; n + 1],
        vec![0; n + 1],
        vec![0; n + 1],
    );
    for i in 1..=n {
        matched[0] = i;
        let mut col = 0;
        let mut seen = vec![false; n + 1];
        let mut slack = vec![i32::MAX; n + 1];
        loop {
            seen[col] = true;
            let row = matched[col];
            let (mut delta, mut next) = (i32::MAX, 0);
            for j in 1..=n {
                if seen[j] {
                    continue;
                }
                let cost = dist[rows[row - 1]][cols[j - 1]] - u[row] - v[j];
                if cost < slack[j] {
                    slack[j] = cost;
                    prev[j] = col;
                }
                if slack[j] < delta {
                    delta = slack[j];
                    next = j;
                }
            }
            for j in 0..=n {
                if seen[j] {
                    u[matched[j]] += delta;
                    v[j] -= delta;
                } else {
                    slack[j] -= delta;
                }
            }
            col = next;
            if matched[col] == 0 {
                break;
            }
        }
        while col != 0 {
            matched[col] = matched[prev[col]];
            col = prev[col];
        }
    }
    -v[0]
}

#[derive(Default)]
struct Frontier {
    queue: BinaryHeap<(i32, i32, State)>,
    parents: Parents,
    costs: GHashMap<u128, i32>,
}
impl Frontier {
    fn seed(&mut self, state: State) {
        self.queue.push((0, 0, state));
        self.parents.insert(state, state);
    }
    fn path(&self, mut state: State) -> Vec<State> {
        let mut path = vec![state];
        while self.parents[&state] != state {
            state = self.parents[&state];
            path.push(state);
        }
        path
    }
}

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
        let mut front = Frontier::default();
        let mut back = Frontier::default();
        front.seed(start);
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
            solver.add_clause(&block);
            if let Some(goal) = enc.pack(&values)
                && goal.1.count_ones() == start.1.count_ones()
            {
                back.seed(goal);
            }
        }
        let goals: Vec<_> = back.queue.iter().map(|n| n.2).collect();
        let target = back.queue.peek()?.2.1;
        let dist = distances(&enc);
        for step in 0..30000 {
            if self.is_interrupted() || front.parents.len() + back.parents.len() > 750000 {
                break;
            }
            let reverse = step % 2 != 0;
            let (here, other, actions) = if reverse {
                (&mut back, &front, &enc.backward)
            } else {
                (&mut front, &back, &enc.forward)
            };
            let Some((_, neg_g, first)) = here.queue.pop() else {
                break;
            };
            // Close over control-only transitions before charging a move.
            let mut stack = vec![first];
            while let Some(state @ (i, z)) = stack.pop() {
                for a in &actions[i] {
                    if z & a.set != a.set || z & a.clear != 0 {
                        continue;
                    }
                    let next = (a.to, z ^ a.flip);
                    let Entry::Vacant(slot) = here.parents.entry(next) else {
                        continue;
                    };
                    slot.insert(state);
                    if other.parents.contains_key(&next) {
                        let mut path = front.path(next);
                        path.reverse();
                        path.extend(back.path(next).into_iter().skip(1));
                        return self.validate_path(&enc, path);
                    }
                    if a.flip == 0 {
                        stack.push(next);
                        continue;
                    }
                    let cost = *here.costs.entry(next.1).or_insert_with(|| {
                        if reverse {
                            assignment(&dist, start.1, next.1)
                        } else {
                            assignment(&dist, next.1, target)
                        }
                    });
                    if cost < INF {
                        here.queue.push((neg_g - 1 - 5 * cost, neg_g - 1, next));
                    }
                }
            }
        }
        drop((front, back, solver));
        let path = regions::search(&enc, start, &goals, || self.is_interrupted())?;
        self.validate_path(&enc, path)
    }

    // Discard the inferred model. Ask for concrete inputs on the original
    // relation, then check every clause, next state and final bad literal.
    fn validate_path(&self, enc: &Encoding, path: Vec<State>) -> Option<BlCex> {
        let ts = &self.ots;
        let mut trace = BlCex::new();
        for (control, data) in path {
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
        let mut solver = cadical::CaDiCaL::new();
        ts.load_trans(&mut solver, true);
        for (i, state) in trace.state.iter().enumerate() {
            if self.is_interrupted() {
                return None;
            }
            let mut assumptions = state.clone();
            if let Some(next) = trace.state.get(i + 1) {
                assumptions.extend(ts.lits_next(next));
            } else {
                assumptions.push(ts.bad[0]);
            }
            if solver.solve_limited(&assumptions, 500) != Some(true) {
                return None;
            }
            trace.input.push(
                ts.input()
                    .map(|v| solver.sat_value_lit(v))
                    .collect::<Option<LitVec>>()?,
            );
        }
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
        assert_eq!(assignment(&d, 3, 12), 4);
        assert_eq!(assignment(&d, 3, 4), INF);
    }

    #[test]
    fn relational_ring_checks_paths_against_the_original_constraints() {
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
        let engine = IC3::new(IC3Config::default(), ts, VarSymbols::default());
        let trace = engine.explicit_cex().unwrap();
        assert_eq!(trace.len(), 6);
        assert_eq!(trace.replay_complete(&engine.ots, true), Some(0));
        let encoding = Encoding::infer(&engine.ots).unwrap();
        assert!(
            engine
                .validate_path(&encoding, vec![(0, 0), (5, 0)])
                .is_none()
        );
    }
}
