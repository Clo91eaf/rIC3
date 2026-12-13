//! Infer a state invariant for a three-entry circular instruction queue.
//! The write side can accept one word while the read side consumes one
//! or two halfwords. Queue occupancy alone does not determine how many
//! instructions can be issued. Learn the control states separately from
//! the relation between the stored words and the instruction counter.
//!
//! All pattern matches, reset values and the projected fixed point are
//! conjectures. Only the two-step check on the original system can prove
//! the property. No input restrictions from the projection are exported.
use super::{IC3, Schedule, phase, validate};
use crate::transys::{Transys, TransysIf};
use aig::Aig;
use logicrs::{Lit, LitVec, LitVvec, Var, satif::Satif};
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};

mod recognize;
use recognize::recognize;

impl IC3 {
    pub(in crate::ic3) fn queue_proof(&mut self) -> bool {
        if self.clock_search == Schedule::Disabled || !self.cfg.adaptive || self.is_interrupted() {
            return false;
        }
        let Some((ts, inv, size)) = prove(&self.ots, || self.is_interrupted()) else {
            return false;
        };
        self.ots = ts;
        self.clock_invariant = Some(inv);
        log::info!("IC3 verified a two-step queue invariant over {size} control states");
        true
    }
}

fn prove(ts: &Transys, stop: impl Fn() -> bool) -> Option<(Transys, LitVvec, usize)> {
    if ts.bad.len() != 1
        || ts.rel.num_var() > 80000
        || ts.input.len() < 4
        || ts.constraint.is_empty()
    {
        return None;
    }
    let phase = phase(ts)?;
    let a = Aig::from(ts);
    if a.num_nodes() > 250000 {
        return None;
    }
    let stages = prefix(&a, 4);
    let initial = stages.last()?;
    // Screen the two phases with three-valued simulation before tracking
    // correlations between unknown signals through structural hashing.
    let quick = steady(&a, initial.clone(), true, &stop)?;
    let (mut d, f, _) = pair(&a, &quick);
    let enable = clock_gate(&d, &f)?;
    let coarse = active(&a, &mut d, &f, enable);
    if !(7..=12).contains(&d.support(coarse.bad).len()) {
        return None;
    }
    drop(d);
    let state = steady(&a, initial.clone(), false, &stop)?;
    let (mut d, f, w) = pair(&a, &state);
    let enable = clock_gate(&d, &f)?;
    let on = active(&a, &mut d, &f, enable);
    let mut model = recognize(&mut d, &on.next, on.bad, enable, &on.cons)?;
    // Include the registered error flag that can persist through a stall.
    let error = only(
        d.support(f.bad)
            .into_iter()
            .filter(|&v| v < on.next.len() && on.next[v] == on.bad),
    )?;
    model.control.push(error);
    let (root, size) = project(&mut d, &model, initial, &state, &f, &w, &stop)?;
    let mut ts = ts.clone();
    let fixed = d.known(&state);
    let mut inv = d.and(root, fixed);
    // Cover the reset prefix in the same phase as the fixed point.
    for row in stages[..stages.len() - 1].iter().step_by(2) {
        let k = d.known(row);
        inv = d.or(inv, k);
    }
    let pred = d.literal(&mut ts, inv)?;
    validate(&ts, &[LitVec::from(!phase), LitVec::from(!pred)], stop)?;
    let cube = LitVec::from_iter([phase, !pred]);
    Some((ts, LitVvec::from_iter([cube]), size))
}

fn pair(a: &Aig, state: &[Wire]) -> (Circuit, Step, Step) {
    let mut d = Circuit::new(a.latchs.len() + 2 * a.inputs.len());
    let f = advance(a, &mut d, state, 0);
    let w = advance(a, &mut d, &f.next, 1);
    (d, f, w)
}

// A gated clock typically drives the most successor multiplexers. Only
// use this cofactor to discover roles. The reachability query keeps both
// enabled and disabled transitions.
fn clock_gate(d: &Circuit, f: &Step) -> Option<Wire> {
    let mut freq = vec![0usize; d.gates.len()];
    for &[x, y] in &d.gates[d.leaves + 1..] {
        freq[index(x)] += 1;
        freq[index(y)] += 1;
    }
    let id = f
        .next
        .iter()
        .map(|x| index(*x))
        .filter(|&v| v > d.leaves)
        .max_by_key(|&v| freq[v])?;
    (freq[id] >= 16).then_some(Circuit::leaf(id))
}
fn active(a: &Aig, d: &mut Circuit, f: &Step, enable: Wire) -> Step {
    let mut first = f.next.clone();
    for x in &mut first {
        if index(*x) == index(enable) {
            *x = 1 ^ (*x & 1);
        }
    }
    advance(a, d, &first, 1)
}
type Wire = u32;
fn index(l: Wire) -> usize {
    (l / 2) as usize
}
fn get(m: &[Wire], l: Wire) -> Wire {
    m[index(l)] ^ (l & 1)
}
fn edge(l: Lit) -> Wire {
    *l.var() * 2 + u32::from(!l.polarity())
}
fn lit(l: Wire) -> Lit {
    if l <= 1 {
        return Lit::constant(l == 1);
    }
    Var::new(index(l)).lit().not_if(l & 1 == 1)
}
#[derive(Default)]
struct Circuit {
    coarse: bool,
    gates: Vec<[Wire; 2]>,
    unique: HashMap<[Wire; 2], Wire>,
    leaves: usize,
}
impl Circuit {
    fn and(&mut self, mut a: Wire, mut b: Wire) -> Wire {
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
type Set = BTreeSet<usize>;
impl Circuit {
    fn new(leaves: usize) -> Self {
        Self {
            leaves,
            gates: vec![[0, 0]; leaves + 1],
            ..Default::default()
        }
    }
    fn distances(&self, roots: impl IntoIterator<Item = Wire>) -> Vec<(usize, usize)> {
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
    fn support(&self, x: Wire) -> Set {
        self.distances([x]).iter().map(|p| p.0).collect()
    }
    fn leaf(v: usize) -> Wire {
        v as Wire * 2
    }
}
struct Step {
    next: Vec<Wire>,
    bad: Wire,
    cons: Vec<Wire>,
}
// Propagate inputs fixed by the current constraints before simplifying fanout.
fn advance(a: &Aig, d: &mut Circuit, state: &[Wire], t: usize) -> Step {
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

    for _ in 0..8 {
        for j in i + n + 1..m.len() {
            let g = a.nodes[j as u32];
            m[j] = d.and(get(&m, edge(g.fanin0)), get(&m, edge(g.fanin1)));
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
fn prefix(a: &Aig, depth: usize) -> Vec<Vec<Wire>> {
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
fn steady(
    a: &Aig,
    mut state: Vec<Wire>,
    coarse: bool,
    stop: &impl Fn() -> bool,
) -> Option<Vec<Wire>> {
    for _ in 0..96 {
        if stop() {
            return None;
        }
        let mut d = Circuit::new(a.latchs.len() + 2 * a.inputs.len());
        d.coarse = coarse;
        let f = advance(a, &mut d, &state, 0);
        let w = advance(a, &mut d, &f.next, 1);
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
fn only<T>(mut a: impl Iterator<Item = T>) -> Option<T> {
    let v = a.next()?;
    a.next().is_none().then_some(v)
}
struct Decoder {
    control: Vec<usize>,
    rd: [usize; 2],
    valid: [usize; 3],
    data: [[[usize; 2]; 2]; 3],
    offset: usize,
    aligned: usize,
    count: [usize; 3],
    output: usize,
    paused: usize,
}
impl Decoder {
    // Scan valid slots in logical read order. Track completed instructions and
    // one pending halfword. An offset at entry skips the first halfword.
    // A low pair of ones denotes the start of a two-halfword instruction.
    fn matches(&self, d: &mut Circuit, state: &[Wire]) -> Wire {
        let mut accept = 0;
        for start in 0..3 {
            let a = state[self.rd[0]] ^ (1 ^ ((start & 1) as Wire));
            let b = state[self.rd[1]] ^ (1 ^ ((start >> 1) as Wire));
            let r = d.and(a, b);
            let mut track = [[0, 0]; 7];
            let offset = state[self.offset];
            track[0] = [offset ^ 1, offset];
            let mut empty = 1;
            for word in 0..3 {
                let slot = (start + word) % 3;
                let valid = state[self.valid[slot]];
                empty = d.and(empty, valid ^ 1);
                for half in 0..2 {
                    let [a, b] = self.data[slot][half].map(|v| state[v]);
                    let long = d.and(a, b);
                    let mut next = [[0, 0]; 7];
                    for k in 0..=word * 2 + half {
                        let [ready, pending] = track[k];
                        let skip = d.and(valid ^ 1, ready);
                        let saved = d.and(valid ^ 1, pending);
                        next[k][0] = d.or(next[k][0], skip);
                        let aligned = d.and(valid, ready);
                        let incomplete = d.and(aligned, long);
                        next[k][1] = d.or(saved, incomplete);
                        let short = d.and(aligned, long ^ 1);
                        let second = d.and(valid, pending);
                        if word == 0 && half == 0 {
                            next[k][0] = d.or(next[k][0], second);
                            next[k + 1][0] = short;
                        } else {
                            next[k + 1][0] = d.or(short, second);
                        }
                    }
                    track = next;
                }
            }
            // The count is only linked to the decode for nonempty active queues.
            let mut hit = empty;
            for (k, [ready, pending]) in track.into_iter().enumerate() {
                let mut count = 0;
                for held in 0..2 {
                    let mut eq = state[self.output] ^ (1 ^ held as Wire);
                    for (j, &v) in self.count.iter().enumerate() {
                        eq = d.and(eq, state[v] ^ (((k + held) >> j & 1) as Wire ^ 1));
                    }
                    count = d.or(count, eq);
                }
                let end = state[self.aligned];
                let ok = d.and(ready, end);
                let missing = d.and(pending, end ^ 1);
                let cursor = d.or(ok, missing);
                let matched = d.and(cursor, count);
                hit = d.or(hit, matched);
            }
            let active = d.and(hit, r);
            accept = d.or(accept, active);
        }
        d.or(accept, state[self.paused])
    }
}
impl Circuit {
    fn or(&mut self, a: Wire, b: Wire) -> Wire {
        self.and(a ^ 1, b ^ 1) ^ 1
    }
    fn solver(&self, roots: impl IntoIterator<Item = Wire>) -> cadical::CaDiCaL {
        let mut s = cadical::CaDiCaL::new();
        s.new_var_to(Var::new(self.gates.len()));
        s.add_clause(&[Lit::TRUE]);
        for h in self.cone(roots) {
            let [x, y] = self.gates[h].map(lit);
            let z = Var::new(h).lit();
            s.add_clause(&[!z, x]);
            s.add_clause(&[!z, y]);
            s.add_clause(&[z, !x, !y]);
        }
        s
    }
    // Shannon expansion of the set of reachable control words.
    fn diagram(&mut self, x: &[usize], states: &mut [u64], j: usize) -> Wire {
        if states.is_empty() {
            return 0;
        }
        if j == x.len() {
            return 1;
        }
        let mut p = 0;
        for k in 0..states.len() {
            if states[k] >> j & 1 == 0 {
                states.swap(p, k);
                p += 1;
            }
        }
        let (lo, hi) = states.split_at_mut(p);
        let u = self.diagram(x, lo, j + 1);
        let v = self.diagram(x, hi, j + 1);
        if u == v {
            return u;
        }
        let left = self.and(Self::leaf(x[j]) ^ 1, u);
        let right = self.and(Self::leaf(x[j]), v);
        self.or(left, right)
    }
    fn known(&mut self, row: &[Wire]) -> Wire {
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
// Each round selects only newly reached control states. All other
// state bits remain free subject to the decoder relation. Under the
// enumeration assumption, block each discovered successor immediately.
fn project(
    d: &mut Circuit,
    model: &Decoder,
    start: &[Wire],
    cur: &[Wire],
    f: &Step,
    w: &Step,
    stop: &impl Fn() -> bool,
) -> Option<(Wire, usize)> {
    let x = &model.control;
    if x.len() > 63 || x.iter().any(|&v| start[v] > 1) {
        return None;
    }
    let init = x
        .iter()
        .enumerate()
        .fold(0, |r, (j, &v)| r | ((start[v] as u64) << j));
    let target = x.iter().map(|&v| w.next[v]).collect::<Vec<_>>();
    let inv = model.matches(d, cur);
    let ok = model.matches(d, &w.next);
    let cons = f.cons.iter().chain(&w.cons).copied();
    let mut s = d.solver(
        cons.clone()
            .chain([inv, ok, f.bad, w.bad])
            .chain(target.iter().copied()),
    );
    for e in cons.chain([inv]) {
        s.add_clause(&[lit(e)]);
    }
    let enumerate = s.new_var().lit();
    let mut states = vec![init];
    let mut begin = 0;
    let mut block = vec![!enumerate];
    for (j, &x) in target.iter().enumerate() {
        block.push(lit(x).not_if(init >> j & 1 != 0));
    }
    s.add_clause(&block);
    for _ in 0..48 {
        let from = states.len();
        let mut choice = Vec::new();
        for &state in &states[begin..] {
            let select = s.new_var().lit();
            choice.push(select);

            for (j, &v) in x.iter().enumerate() {
                let bit = state >> j & 1 != 0;
                s.add_clause(&[!select, lit(cur[v]).not_if(!bit)]);
            }
        }
        let guard = s.new_var().lit();
        choice.push(!guard);
        s.add_clause(&choice);
        for violation in [f.bad, w.bad, ok ^ 1] {
            if stop() || s.solve_limited(&[guard, lit(violation)], 30000)? {
                return None;
            }
        }
        while !stop() && s.solve_limited(&[guard, enumerate], 30000)? {
            let mut q = vec![!enumerate];
            let mut bits = 0;
            for (j, &e) in target.iter().enumerate() {
                let b = s.sat_value(lit(e))?;
                q.push(lit(e).not_if(b));
                if b {
                    bits |= 1 << j
                }
            }
            states.push(bits);
            s.add_clause(&q);
            if states.len() > 4096 {
                return None;
            }
        }
        if stop() {
            return None;
        }
        if states.len() == from {
            let allowed = d.diagram(x, &mut states, 0);
            let iv = d.and(allowed, inv);
            return Some((iv, from));
        }
        s.add_clause(&[!guard]);
        begin = from;
    }
    None
}
impl Circuit {
    fn literal(&self, ts: &mut Transys, root: Wire) -> Option<Lit> {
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

#[cfg(test)]
mod tests {
    use super::*;

    fn decoder() -> Decoder {
        Decoder {
            control: vec![1, 2],
            rd: [1, 2],
            valid: [3, 4, 5],
            data: [[[6, 7], [8, 9]], [[10, 11], [12, 13]], [[14, 15], [16, 17]]],
            offset: 18,
            aligned: 19,
            count: [20, 21, 22],
            output: 23,
            paused: 24,
        }
    }

    #[test]
    fn decode_wrapping_words_with_offset_and_pending_halfword() {
        let model = decoder();
        let mut d = Circuit::new(24);
        let mut row = [0; 25];
        for start in 0..3 {
            row[1] = start as Wire & 1;
            row[2] = start as Wire >> 1;
            for words in 1..=3 {
                for j in 0..3 {
                    row[model.valid[(start + j) % 3]] = Wire::from(j < words);
                }
                for pattern in 0..64usize {
                    for j in 0..6 {
                        let [a, b] = model.data[(start + j / 2) % 3][j % 2];
                        row[a] = 1;
                        row[b] = ((pattern >> j) & 1) as Wire;
                    }
                    for offset in 0..=1 {
                        row[18] = offset as Wire;
                        let mut cursor = offset;
                        let mut done = 0;
                        while cursor < 2 * words {
                            cursor += 1 + ((pattern >> cursor) & 1);
                            if cursor <= 2 * words {
                                done += 1;
                            }
                        }
                        for held in 0..=1 {
                            row[23] = held;
                            row[19] = Wire::from(cursor == 2 * words);
                            for (j, &v) in model.count.iter().enumerate() {
                                row[v] = ((done + held) >> j) & 1;
                            }
                            assert_eq!(model.matches(&mut d, &row), 1);
                            row[19] ^= 1;
                            assert_eq!(model.matches(&mut d, &row), 0);
                            row[19] ^= 1;
                            row[20] ^= 1;
                            assert_eq!(model.matches(&mut d, &row), 0);
                            row[24] = 1;
                            assert_eq!(model.matches(&mut d, &row), 1);
                            row[24] = 0;
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn projected_fixed_point_rejects_either_bad_phase_and_invalid_decoder() {
        let mut d = Circuit::new(24);
        let model = decoder();
        let start = vec![0; 25];
        let mut cur = start.clone();
        cur[1] = Circuit::leaf(1);
        let mut step = Step {
            next: start.clone(),
            bad: 0,
            cons: vec![],
        };
        step.next[1] = cur[1] ^ 1;
        let first = Step {
            next: cur.clone(),
            bad: 0,
            cons: vec![],
        };
        let check =
            |d: &mut Circuit, f: &Step, w: &Step| project(d, &model, &start, &cur, f, w, &|| false);
        // Bit one toggles freely, while bit two is always zero.
        assert_eq!(
            check(&mut d, &first, &step),
            Some((Circuit::leaf(2) ^ 1, 2))
        );
        let failure = Step {
            bad: cur[1],
            next: cur.clone(),
            cons: vec![],
        };
        assert_eq!(check(&mut d, &failure, &step), None);
        step.bad = cur[1];
        assert_eq!(check(&mut d, &first, &step), None);
        step.bad = 0;
        step.next[3] = 1;
        assert_eq!(check(&mut d, &first, &step), None);
    }
}
