//! Symbolic simulation at a fixed clock phase. Use known latch values
//! and structural sharing to discover constants that survive two ticks.
//! The resulting state predicate still needs an independent induction check.
use crate::transys::{Transys, TransysIf};
use aig::Aig;
use giputils::hash::GHashMap;
use logicrs::Lit;
use std::collections::{BTreeSet, HashSet, VecDeque};

pub(super) fn pair(a: &Aig, state: &[Wire]) -> (Circuit, Step, Step) {
    let mut d = Circuit::new(a.latchs.len() + 2 * a.inputs.len());
    let f = advance(a, &mut d, state, 0);
    let w = advance(a, &mut d, &f.next, 1);
    (d, f, w)
}

pub(in crate::ic3) type Wire = u32;
pub(in crate::ic3) fn index(l: Wire) -> usize {
    (l / 2) as usize
}
pub(in crate::ic3) fn get(m: &[Wire], l: Wire) -> Wire {
    m[index(l)] ^ (l & 1)
}
pub(in crate::ic3) fn edge(l: Lit) -> Wire {
    *l.var() * 2 + u32::from(!l.polarity())
}
#[derive(Default)]
pub(in crate::ic3) struct Circuit {
    coarse: bool,
    pub(in crate::ic3) gates: Vec<[Wire; 2]>,
    unique: GHashMap<[Wire; 2], Wire>,
    pub(super) leaves: usize,
}
impl Circuit {
    pub(in crate::ic3) fn and(&mut self, mut a: Wire, mut b: Wire) -> Wire {
        if self.coarse && a > 1 && b > 1 {
            return Wire::MAX;
        }
        loop {
            if a < b {
                std::mem::swap(&mut a, &mut b)
            }
            if b == 0 || a == b ^ 1 {
                return 0;
            }
            if a == b || b == 1 {
                return a;
            }
            if index(a) > self.leaves {
                let [x, y] = self.gates[index(a)];
                if a & 1 == 0 {
                    if x == b || y == b {
                        return a;
                    }
                    if x == b ^ 1 || y == b ^ 1 {
                        return 0;
                    }
                } else if x == b ^ 1 || y == b ^ 1 {
                    return b;
                } else if x == b {
                    a = y ^ 1;
                    continue;
                } else if y == b {
                    a = x ^ 1;
                    continue;
                }
            }
            break;
        }
        *self.unique.entry([a, b]).or_insert_with(|| {
            self.gates.push([a, b]);
            2 * (self.gates.len() as u32 - 1)
        })
    }
}
pub(super) type Set = BTreeSet<usize>;
impl Circuit {
    pub(in crate::ic3) fn new(leaves: usize) -> Self {
        Self {
            leaves,
            gates: vec![[0, 0]; leaves + 1],
            ..Default::default()
        }
    }
    pub(super) fn distances(&self, roots: impl IntoIterator<Item = Wire>) -> Vec<(usize, usize)> {
        let mut q = roots
            .into_iter()
            .map(|x| (index(x), 0))
            .collect::<VecDeque<_>>();
        let mut out = vec![];
        let mut seen = HashSet::new();
        while let Some((v, dep)) = q.pop_front() {
            if v == 0 || !seen.insert(v) {
                continue;
            }
            if v <= self.leaves {
                out.push((v, dep));
                continue;
            }
            for x in self.gates[v] {
                q.push_back((index(x), dep + 1))
            }
        }
        out
    }
    pub(super) fn support(&self, x: Wire) -> Set {
        self.distances([x]).iter().map(|p| p.0).collect()
    }
    pub(in crate::ic3) fn leaf(v: usize) -> Wire {
        v as Wire * 2
    }
}
pub(super) struct Step {
    pub(super) next: Vec<Wire>,
    pub(super) bad: Wire,
    pub(super) cons: Vec<Wire>,
}
// Propagate inputs fixed by the current constraints before simplifying fanout.
pub(super) fn advance(a: &Aig, d: &mut Circuit, state: &[Wire], t: usize) -> Step {
    simulate(a, d, state, t, &mut [])
}

// A widening round typically changes only a few cones. Retain the
// previous evaluation for each pass of each tick in the same circuit.
// The input of a forced clock changes between passes, so a pass must
// save its values before the next round of constraint propagation.
fn simulate(a: &Aig, d: &mut Circuit, state: &[Wire], t: usize, cache: &mut [Vec<Wire>]) -> Step {
    let n = a.latchs.len();
    let i = a.inputs.len();
    let mut m = vec![0; a.num_nodes() as usize];
    let start = n + t * i;
    for (j, &v) in a.inputs.iter().enumerate() {
        m[*v as usize] = Circuit::leaf(start + j + 1);
    }
    for (r, &v) in a.latchs.iter().zip(state.iter().skip(1)) {
        m[*r.input as usize] = v;
    }

    for pass in 0..8 {
        let prev = cache.get_mut(pass);
        let old = prev.as_deref().filter(|row| !row.is_empty());
        for j in i + n + 1..m.len() {
            let g = a.nodes[j as u32];
            let (x, y) = (edge(g.fanin0), edge(g.fanin1));
            m[j] = if let Some(last) = old
                && last[index(x)] == m[index(x)]
                && last[index(y)] == m[index(y)]
            {
                last[j]
            } else {
                d.and(get(&m, x), get(&m, y))
            };
        }
        if let Some(prev) = prev {
            prev.clone_from(&m);
        }
        let mut change = false;
        for &c in &a.constraints {
            let r = get(&m, edge(c));
            if start < index(r) && index(r) <= start + i && m[index(r) - start] > 1 {
                m[index(r) - start] = 1 ^ (r & 1);
                change = true;
            }
        }
        if !change {
            break;
        }
    }
    let mut next = vec![0];
    for r in &a.latchs {
        let x = get(&m, edge(r.next));
        next.push(x);
    }
    Step {
        next,
        bad: get(&m, edge(a.bads[0])),
        cons: a.constraints.iter().map(|&x| get(&m, edge(x))).collect(),
    }
}
// Keep constants and forget all other relations between ticks.
fn constants(s: &[Wire]) -> Vec<Wire> {
    s.iter()
        .enumerate()
        .map(|(j, &x)| if x <= 1 { x } else { Circuit::leaf(j) })
        .collect()
}
pub(super) fn prefix(a: &Aig, depth: usize) -> Vec<Vec<Wire>> {
    let mut d = Circuit::new(a.latchs.len() + depth * a.inputs.len());
    let mut state = vec![0];
    for (j, r) in a.latchs.iter().enumerate() {
        state.push(r.init.map(edge).unwrap_or(Circuit::leaf(j + 1)));
    }
    let mut out = vec![constants(&state)];
    for t in 0..depth {
        state = advance(a, &mut d, &state, t).next;
        out.push(constants(&state));
    }
    out
}
pub(super) enum Tracking {
    Ternary,
    Symbolic,
    Safety,
}

pub(super) fn steady(
    a: &Aig,
    mut state: Vec<Wire>,
    mode: Tracking,
    stop: &impl Fn() -> bool,
) -> Option<Vec<Wire>> {
    let mut d = Circuit::new(a.latchs.len() + 2 * a.inputs.len());
    d.coarse = matches!(mode, Tracking::Ternary);
    // Reuse the two most common passes (before and after fixing the
    // clock). Ternary evaluation does no hashing and needs no cache.
    let passes = if d.coarse { 0 } else { 2 };
    let mut left = vec![Vec::new(); passes];
    let mut right = vec![Vec::new(); passes];
    for _ in 0..96 {
        if stop() {
            return None;
        }
        // Widening carries only constants and leaves between rounds.
        // Bound the retained arena and invalidate both caches together.
        if d.gates.len() > 4 * a.num_nodes() as usize {
            d = Circuit::new(d.leaves);
            for row in left.iter_mut().chain(&mut right) {
                row.clear();
            }
        }
        let f = simulate(a, &mut d, &state, 0, &mut left);
        let w = simulate(a, &mut d, &f.next, 1, &mut right);
        // Losing a constant during widening can also lose the safety
        // conjecture. Abandon just this attempt in that case.
        if matches!(mode, Tracking::Safety) && (f.bad != 0 || w.bad != 0) {
            return None;
        }
        let mut changed = false;
        for (j, (x, &y)) in state.iter_mut().zip(&w.next).enumerate() {
            if *x <= 1 && *x != y {
                *x = Circuit::leaf(j);
                changed = true;
            }
        }
        if !changed {
            return Some(state);
        }
    }
    None
}
impl Circuit {
    pub(super) fn cone_mask(&self, roots: impl IntoIterator<Item = Wire>) -> Vec<bool> {
        let mut mark = vec![false; self.gates.len()];
        let mut stack: Vec<_> = roots.into_iter().map(index).collect();
        while let Some(v) = stack.pop() {
            if !std::mem::replace(&mut mark[v], true) && v > self.leaves {
                stack.extend(self.gates[v].map(index));
            }
        }
        mark
    }
    pub(super) fn cone(&self, roots: impl IntoIterator<Item = Wire>) -> Vec<usize> {
        let mark = self.cone_mask(roots);
        (self.leaves + 1..mark.len()).filter(|&v| mark[v]).collect()
    }
    pub(super) fn or(&mut self, a: Wire, b: Wire) -> Wire {
        self.and(a ^ 1, b ^ 1) ^ 1
    }
    pub(super) fn known(&mut self, row: &[Wire]) -> Wire {
        // Reset can assign thousands of latches. Keep certificate depth
        // logarithmic even when all latches start at known values.
        let mut level = row
            .iter()
            .enumerate()
            .skip(1)
            .filter_map(|(j, &v)| (v < 2).then_some(Self::leaf(j) ^ (v ^ 1)))
            .collect::<Vec<_>>();
        while level.len() > 1 {
            let n = level.len();
            for i in 0..n / 2 {
                level[i] = self.and(level[2 * i], level[2 * i + 1]);
            }
            if n % 2 != 0 {
                level[n / 2] = level[n - 1];
            }
            level.truncate(n.div_ceil(2));
        }
        level.first().copied().unwrap_or(1)
    }
}
impl Circuit {
    pub(super) fn literal(&self, ts: &mut Transys, root: Wire) -> Option<Lit> {
        let mut m = vec![None; self.gates.len()];
        m[0] = Some(Lit::FALSE);
        for (j, v) in ts.latch().enumerate() {
            m[j + 1] = Some(v.lit());
        }
        let lookup = |m: &[Option<Lit>], x: Wire| m[index(x)].map(|e| e.not_if(x & 1 == 1));
        for j in self.cone([root]) {
            let [a, b] = self.gates[j];
            let (x, y) = (lookup(&m, a)?, lookup(&m, b)?);
            m[j] = Some(ts.rel.new_and([x, y]));
        }
        lookup(&m, root)
    }
}

// Initially retain just the reset values of the eventual constant
// registers. Their fanins may need additional reset values on the first
// clock pair. Restore those from the initial cube when simulation cannot
// establish the required next value or rule out an intermediate error.
fn initial_cube(a: &Aig, initial: &[Wire], fixed: &[Wire]) -> Vec<Wire> {
    let mut row = initial.to_vec();
    for (j, x) in row.iter_mut().enumerate().skip(1) {
        if fixed[j] > 1 {
            *x = Circuit::leaf(j);
        }
    }
    let (d, first, second) = pair(a, &row);
    let unresolved = fixed
        .iter()
        .zip(&second.next)
        .filter_map(|(&value, &next)| (value <= 1 && next != value).then_some(next));
    for (v, _) in d.distances(unresolved.chain([first.bad, second.bad])) {
        if v < row.len() {
            row[v] = initial[v];
        }
    }
    row
}

pub(super) fn project_constants(ts: &Transys, stop: impl Fn() -> bool) -> Option<(Transys, Lit)> {
    let a = Aig::from(ts);
    if a.num_nodes() > 1_000_000 || stop() {
        return None;
    }
    let stages = prefix(&a, 2);
    let fixed = steady(&a, stages[2].clone(), Tracking::Safety, &stop)?;
    let initial = initial_cube(&a, &stages[0], &fixed);
    if stop() {
        return None;
    }
    let mut d = Circuit::new(a.latchs.len());
    let reset = d.known(&initial);
    let running = d.known(&fixed);
    let root = d.or(reset, running);
    let mut ts = ts.clone();
    let pred = d.literal(&mut ts, root)?;
    Some((ts, pred))
}

#[cfg(test)]
mod tests {
    use super::super::{PhaseInvariant, phase};
    use super::*;

    fn prove_constants(ts: &Transys, ph: Lit, stop: impl Fn() -> bool) -> Option<()> {
        let (extended, pred) = project_constants(ts, &stop)?;
        PhaseInvariant::Predicate(pred).certify(ts, Some(extended), ph, stop)?;
        Some(())
    }

    // The source is fixed at reset only. Its first value is copied into
    // a permanent register, so dropping its initial value loses the proof.
    fn capture() -> Transys {
        let mut ts = Transys::new();
        let clock = ts.new_var();
        ts.add_input(clock);
        let data = ts.new_var();
        ts.add_input(data);
        let phase = ts.new_var();
        ts.add_latch(phase, Some(Lit::FALSE), !phase.lit());
        ts.constraint
            .push(ts.rel.new_xnor(clock.lit(), phase.lit()));
        let reset = ts.new_var();
        ts.add_latch(reset, Some(Lit::TRUE), Lit::FALSE);
        let source = ts.new_var();
        ts.add_latch(source, Some(Lit::FALSE), data.lit());
        let stored = ts.new_var();
        let select = ts.rel.new_and([reset.lit(), source.lit()]);
        let hold = ts.rel.new_and([!reset.lit(), stored.lit()]);
        let next = ts.rel.new_or([select, hold]);
        ts.add_latch(stored, Some(Lit::FALSE), next);
        let delayed = ts.new_var();
        ts.add_latch(delayed, Some(Lit::FALSE), reset.lit());
        ts.bad.push(stored.lit());
        ts
    }

    #[test]
    fn cached_passes_track_both_clock_phases_and_changed_state() {
        let ts = capture();
        let a = Aig::from(&ts);
        let mut d = Circuit::new(a.latchs.len() + 2 * a.inputs.len());
        let mut cache = [Vec::new(), Vec::new()];
        let mut state = prefix(&a, 0).pop().unwrap();
        for round in 0..24 {
            // Change the clock cofactor and alternate between concrete
            // values and unknowns. Repeat some rows to exercise reuse.
            state[1] = (round / 2) % 2;
            state[2] = (round / 4) % 2;
            state[3] = [0, 1, Circuit::leaf(3)][round as usize / 8];
            let actual = simulate(&a, &mut d, &state, 0, &mut cache);
            let expected = advance(&a, &mut d, &state, 0);
            assert_eq!(actual.next, expected.next);
            assert_eq!(actual.cons, expected.cons);
            assert_eq!(actual.bad, expected.bad);
        }
        assert!(cache.iter().all(|pass| !pass.is_empty()));
    }

    #[test]
    fn recover_the_transient_source_of_a_constant() {
        let ts = capture();
        let a = Aig::from(&ts);
        let rows = prefix(&a, 2);
        let fixed = steady(&a, rows[2].clone(), Tracking::Safety, &|| false).unwrap();
        assert!(fixed[3] > 1);
        assert_eq!(initial_cube(&a, &rows[0], &fixed)[3], 0);
        let ph = phase(&ts).unwrap();
        assert!(prove_constants(&ts, ph, || false).is_some());
        assert!(prove_constants(&ts, ph, || true).is_none());
    }

    #[test]
    fn reject_bad_reset_and_intermediate_states() {
        let mut ts = capture();
        let ph = phase(&ts).unwrap();
        for i in [1, 4] {
            ts.bad[0] = ts.latch[i].lit();
            assert!(prove_constants(&ts, ph, || false).is_none());
        }
        ts.bad[0] = ts.latch[3].lit();
        ts.init.remove(&ts.latch[2]);
        assert!(prove_constants(&ts, ph, || false).is_none());
    }
}
