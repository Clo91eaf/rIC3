//! Enumerate interleaved machines with a sticky invalid state. A SAT
//! check first proves that a live successor requires exactly one input.
//! We then cover every such input at every reachable live state.
use crate::{
    BlProof,
    transys::{Transys, TransysIf},
};
use cadical::CaDiCaL;
use logicrs::Lit;
use std::collections::HashMap;

pub(super) fn prove(ts: &Transys, stop: impl Fn() -> bool) -> Option<Closure> {
    if !ts.constraint.is_empty()
        || ts.bad.len() != 1
        || ts.init.len() != ts.latch.len()
        || !(512..=2048).contains(&ts.latch.len())
        || !(64..=128).contains(&ts.input.len())
        || ts.rel.num_var() > 50000
        || stop()
    {
        return None;
    }
    // A state whose *current* input is bad must not be dropped just
    // because that input leads to an invalid successor.
    let fan = ts.rel.fanins([ts.bad[0].var()]);
    if ts.input().any(|v| fan.contains(&v)) || ts.latch().filter(|v| fan.contains(v)).count() > 32 {
        return None;
    }
    let live = exclusive(ts)?;
    let machine = Machine::compile(ts, live)?;
    let states = explore(ts, &machine, &stop)?;
    log::info!(
        "IC3 closed {} live states under {} exclusive inputs",
        states.len() / ts.latch.len().div_ceil(64),
        ts.input.len()
    );
    Some(Closure::new(states, ts, &machine, live))
}

// Check bad -> live, live' -> live and live' -> exactly-one(inputs).
// A timeout or a counterexample to any implication rejects the reduction.
fn exclusive(ts: &Transys) -> Option<Lit> {
    let mut trans = ts.clone();
    let mut one = Lit::FALSE;
    let mut mult = Lit::FALSE;
    for i in ts.input() {
        let pair = trans.rel.new_and([one, i.lit()]);
        mult = trans.rel.new_or([mult, pair]);
        one = trans.rel.new_or([one, i.lit()]);
    }
    let invalid_inputs = trans.rel.new_or([!one, mult]);
    let mut sat = CaDiCaL::new();
    trans.load_trans(&mut sat, true);
    let vars = ts.rel.fanins([ts.bad[0].var()]);
    for v in ts.latch().filter(|v| vars.contains(v)) {
        let active = v.lit().not_if(!ts.init(v)?.try_constant()?);
        let next = ts.next(active);
        if sat.solve_limited(&[ts.bad[0], !active], 1000)? {
            continue;
        }

        if sat.solve_limited(&[!active, next], 1000)? {
            continue;
        }
        if sat.solve_limited(&[invalid_inputs, next], 10000)? {
            continue;
        }
        return Some(active);
    }
    None
}

// Wires use complemented edges. Wire 0 is false. Share equal
// subexpressions between the input cofactors.
type Wire = usize;
struct Circuit {
    nodes: Vec<(Wire, Wire)>,
    unique: HashMap<(Wire, Wire), Wire>,
}

impl Circuit {
    fn and(&mut self, a: Wire, b: Wire) -> Wire {
        let pair = (a.min(b), a.max(b));
        if pair.0 == 0 || a == b ^ 1 {
            return 0;
        }
        if pair.0 == 1 || a == b {
            return pair.1;
        }
        *self.unique.entry(pair).or_insert_with(|| {
            let id = self.nodes.len() * 2;
            self.nodes.push(pair);
            id
        })
    }
    fn or(&mut self, a: Wire, b: Wire) -> Wire {
        self.and(a ^ 1, b ^ 1) ^ 1
    }
    fn cone(&self, roots: impl IntoIterator<Item = Wire>, cut: &[bool]) -> Vec<Gate> {
        let mut seen = cut.to_vec();
        let mut stack = roots.into_iter().collect::<Vec<_>>();
        while let Some(x) = stack.pop() {
            let id = x / 2;
            if std::mem::replace(&mut seen[id], true) {
                continue;
            }
            let (a, b) = self.nodes[id];
            stack.extend([a, b]);
        }
        self.nodes
            .iter()
            .enumerate()
            .filter_map(|(j, &(a, b))| (seen[j] && !cut[j]).then_some(Gate { dst: 2 * j, a, b }))
            .collect()
    }
}
struct Gate {
    dst: Wire,
    a: Wire,
    b: Wire,
}
struct Action {
    live: Wire,
    changes: Vec<(usize, Wire)>,
    local: Vec<Gate>,
}
struct Machine {
    actions: Vec<Action>,
    shared: Vec<Gate>,
    bad: Wire,
    variables: usize,
}

// Evaluate positive output clauses only after establishing that every
// assignment forces a value. A truth table fits in one word per polarity.
// Reject conflicting outputs and definitions that read later gates.
fn check_definitions(ts: &Transys) -> Option<()> {
    let mut order = vec![false; ts.rel.num_var()];
    order[0] = true;
    for v in ts.input().chain(ts.latch()) {
        if std::mem::replace(&mut order[usize::from(v)], true) {
            return None;
        }
    }
    for (v, cs) in ts.rel.iter().skip(1) {
        if cs.is_empty() {
            continue;
        }
        let dep = ts.rel.dep(v);
        if dep.len() > 6 || dep.iter().any(|&x| !order[usize::from(x)]) {
            return None;
        }
        let mut forced = [0u64; 2];
        for c in cs {
            let (&z, xs) = c.as_slice().split_last()?;
            if z.var() != v {
                return None;
            }
            let mut required = u64::MAX;
            for x in xs {
                let i = dep.iter().position(|&d| d == x.var())?;
                let mask = u64::MAX / ((1u64 << (1 << i)) + 1);
                required &= if x.polarity() { mask } else { !mask };
            }
            forced[usize::from(z.polarity())] |= required;
        }
        if forced[0] ^ forced[1] != u64::MAX {
            return None;
        }
        if std::mem::replace(&mut order[usize::from(v)], true) {
            return None;
        }
    }
    if ts.latch().any(|v| !order[usize::from(ts.var_next(v))])
        || !order[usize::from(ts.bad[0].var())]
    {
        return None;
    }
    Some(())
}

impl Machine {
    fn compile(ts: &Transys, live: Lit) -> Option<Self> {
        check_definitions(ts)?;
        let n = ts.latch.len();
        let mut dag = Circuit {
            nodes: vec![(0, 0); n + 1],
            unique: HashMap::new(),
        };
        let mut actions = vec![];
        let mut env = vec![0; ts.rel.num_var()];
        for (j, v) in ts.latch().enumerate() {
            env[usize::from(v)] = 2 * (j + 1);
        }
        let gates = ts
            .rel
            .iter()
            .skip(1)
            .filter(|(_, c)| !c.is_empty())
            .collect::<Vec<_>>();
        let mut bad = 0;
        let read = |e: &[usize], x: Lit| e[usize::from(x.var())] ^ usize::from(!x.polarity());
        for input in ts.input() {
            env[usize::from(input)] = 1;
            for &(v, cs) in &gates {
                let mut y = 0;
                for c in cs {
                    let (&z, args) = c.as_slice().split_last()?;
                    if !z.polarity() {
                        continue;
                    }
                    let term = args.iter().fold(1, |a, &x| dag.and(a, read(&env, x) ^ 1));
                    y = dag.or(y, term);
                }
                env[usize::from(v)] = y;
            }
            let guard = read(&env, ts.next(live));
            let changes = ts
                .latch()
                .enumerate()
                .filter_map(|(j, v)| {
                    let x = read(&env, ts.next(v.lit()));
                    (x != 2 * (j + 1) && v != live.var()).then_some((j, x))
                })
                .collect();
            actions.push(Action {
                live: guard,
                changes,
                local: vec![],
            });
            bad = dag.or(bad, read(&env, ts.bad[0]));
            env[usize::from(input)] = 0;
            if dag.nodes.len() > 500000 {
                return None;
            }
        }
        // Compute guards and the property once per batch. A transition
        // whose guard is false in all lanes needs no datapath evaluation.
        let mut cut = vec![false; dag.nodes.len()];
        cut[..=n].fill(true);
        let shared = dag.cone(actions.iter().map(|a| a.live).chain([bad]), &cut);
        for g in &shared {
            cut[g.dst / 2] = true;
        }
        for a in &mut actions {
            a.local = dag.cone(a.changes.iter().map(|&(_, x)| x), &cut);
        }
        Some(Self {
            actions,
            shared,
            bad,
            variables: dag.nodes.len(),
        })
    }
}

// Exchange row and column indices one bit at a time. Afterward each
// word contains a single latch value from up to 64 successive states.
fn transpose(a: &mut [u64; 64]) {
    for shift in [1, 2, 4, 8, 16, 32] {
        let low = u64::MAX / ((1u64 << shift) + 1);
        for base in (0..64).step_by(shift * 2) {
            for i in base..base + shift {
                let d = (a[i] >> shift ^ a[i + shift]) & low;
                a[i] ^= d << shift;
                a[i + shift] ^= d;
            }
        }
    }
}

fn eval(gates: &[Gate], env: &mut [u64]) {
    for &Gate { dst, a, b } in gates {
        let x = env[a] & env[b];
        env[dst] = x;
        env[dst + 1] = !x;
    }
}

// The queue also owns the keys of the visited table. Every hash
// collision is resolved by comparing all words, including the tail.
fn explore(ts: &Transys, m: &Machine, stop: &impl Fn() -> bool) -> Option<Vec<u64>> {
    let width = ts.latch.len().div_ceil(64);
    let mut queue = vec![0; width];
    for (i, v) in ts.latch().enumerate() {
        if ts.init(v)?.try_constant()? {
            queue[i / 64] |= 1u64 << (i % 64);
        }
    }
    // At most 5/8 of the slots may be used. With 2048 latches
    // even the last stored offset fits in a u32.
    let limit = 1usize << ts.latch.len().clamp(10, 23);
    let mut table = vec![0u32; limit];
    let mut temp = queue.clone();
    let index = |s: &[u64]| {
        s.iter().fold(0u64, |a, &x| {
            let t = (a ^ x).wrapping_mul(0x9e3779b97f4a7c15);
            t ^ (t >> 32)
        }) as usize
            & (limit - 1)
    };
    table[index(&temp)] = 1;
    let mut env = vec![0; 2 * (m.variables + 64)];
    env[1] = !0;
    let mut head = 0;

    while head < queue.len() {
        if stop() {
            return None;
        }
        let k = ((queue.len() - head) / width).min(64);
        let mask = u64::MAX >> (64 - k);
        for j in 0..width {
            let mut a = [0u64; 64];
            for i in 0..k {
                a[i] = queue[head + i * width + j];
            }
            transpose(&mut a);
            for (b, x) in a.into_iter().enumerate() {
                let id = 2 * (j * 64 + b + 1);
                env[id] = x;
                env[id + 1] = !x;
            }
        }
        eval(&m.shared, &mut env);
        if env[m.bad] & mask != 0 {
            return None;
        }
        for act in &m.actions {
            let mut active = env[act.live] & mask;
            if active == 0 {
                continue;
            }
            eval(&act.local, &mut env);
            while active != 0 {
                let lane = active.trailing_zeros() as usize;
                active &= active - 1;

                let off = head + lane * width;
                temp.copy_from_slice(&queue[off..off + width]);
                for &(j, x) in &act.changes {
                    let bit = (env[x] >> lane) & 1;
                    let word = &mut temp[j / 64];
                    *word = (*word & !(1u64 << (j % 64))) | (bit << (j % 64));
                }
                let mut id = index(&temp);
                loop {
                    let saved = table[id] as usize;
                    if saved == 0 {
                        if queue.len() / width >= limit * 5 / 8 {
                            return None;
                        }
                        table[id] = 1 + queue.len() as u32;
                        queue.extend_from_slice(&temp);
                        break;
                    }
                    if queue[saved - 1..saved - 1 + width] == temp {
                        break;
                    }
                    id = (id + 1) & (table.len() - 1);
                }
            }
        }
        head += k * width;
    }

    Some(queue)
}

pub(super) struct Closure {
    states: Vec<u64>,
    live: Lit,
    order: Vec<usize>,
}

// Only a certificate request builds this diagram. Keep columns written
// by the same action together, and intern the remaining choices at each
// level. Each edge tests a complete chunk of the original latch values.
const CHUNK: usize = 24;
#[derive(Default)]
struct Level {
    matches: HashMap<u32, Lit>,
    suffixes: HashMap<Vec<(u32, Lit)>, Lit>,
}
struct Builder {
    rows: Vec<u32>,
    bits: Vec<usize>,
    levels: Vec<Level>,
}

impl Builder {
    fn diagram(&mut self, proof: &mut Transys, order: &[usize], level: usize) -> Lit {
        if level == self.levels.len() {
            return Lit::TRUE;
        }
        let mut rest = order;
        let mut arms = vec![];
        while let Some(&first) = rest.first() {
            let v = self.rows[first + level];
            let split = rest.partition_point(|&i| self.rows[i + level] == v);
            let tail = self.diagram(proof, &rest[..split], level + 1);
            arms.push((v, tail));
            rest = &rest[split..];
        }
        let layer = &mut self.levels[level];
        if let Some(&result) = layer.suffixes.get(&arms) {
            return result;
        }
        let begin = level * CHUNK;
        let chunk = &self.bits[begin..(begin + CHUNK).min(self.bits.len())];
        let mut terms = Vec::with_capacity(arms.len());
        for &(v, tail) in &arms {
            let &mut condition = layer.matches.entry(v).or_insert_with(|| {
                proof.rel.new_and(
                    chunk
                        .iter()
                        .enumerate()
                        .map(|(b, &j)| proof.latch[j].lit().not_if(v >> b & 1 == 0)),
                )
            });
            terms.push(proof.rel.new_and([condition, tail]));
        }
        let result = proof.rel.new_or(terms);
        layer.suffixes.insert(arms, result);
        result
    }
}

impl Closure {
    fn new(states: Vec<u64>, ts: &Transys, machine: &Machine, live: Lit) -> Self {
        let mut score = vec![0; ts.latch.len()];
        for (i, a) in machine.actions.iter().enumerate().rev() {
            for &(j, _) in &a.changes {
                score[j] = i;
            }
        }
        let mut order: Vec<usize> = (0..score.len()).collect();
        order.sort_by_key(|&j| std::cmp::Reverse(score[j]));
        Self {
            states,
            live,
            order,
        }
    }
    pub(super) fn proof(&self, ts: &Transys) -> BlProof {
        let mut proof = ts.clone();
        let n = ts.latch.len();
        let width = n.div_ceil(64);
        let initial = &self.states[..width];
        let mut varying = vec![0u64; width];
        for row in self.states.chunks_exact(width) {
            for j in 0..width {
                varying[j] |= row[j] ^ initial[j];
            }
        }
        let mut bits = vec![];
        let mut fixed = vec![];
        for &j in &self.order {
            if varying[j / 64] >> (j % 64) & 1 == 0 {
                fixed.push(
                    ts.latch[j]
                        .lit()
                        .not_if(initial[j / 64] >> (j % 64) & 1 == 0),
                );
            } else {
                bits.push(j);
            }
        }
        if !bits.is_empty() {
            let k = bits.len().div_ceil(CHUNK);
            let mut rows = Vec::with_capacity(k * (self.states.len() / width));
            for row in self.states.chunks_exact(width) {
                for part in bits.chunks(CHUNK) {
                    rows.push(part.iter().enumerate().fold(0u32, |x, (b, &j)| {
                        x | (((row[j / 64] >> (j % 64)) as u32 & 1) << b)
                    }));
                }
            }
            let mut order = (0..rows.len()).step_by(k).collect::<Vec<_>>();
            order.sort_unstable_by(|&i, &j| rows[i..i + k].cmp(&rows[j..j + k]));
            let mut dag = Builder {
                rows,
                bits,
                levels: (0..k).map(|_| Level::default()).collect(),
            };
            fixed.push(dag.diagram(&mut proof, &order, 0));
        }
        let member = proof.rel.new_and(fixed);
        let outside = proof.rel.new_and([self.live, !member]);
        proof.bad[0] = proof.rel.new_or([ts.bad[0], outside]);
        BlProof::new(proof)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lane_transposition_preserves_coordinates() {
        let mut data = [0u64; 64];
        for (i, x) in data.iter_mut().enumerate() {
            *x = 0xda34b35424f5854du64.wrapping_mul(i as u64 + 2);
        }
        let before = data;
        transpose(&mut data);
        for (i, &a) in before.iter().enumerate() {
            for (j, &b) in data.iter().enumerate() {
                assert_eq!(a >> j & 1, b >> i & 1);
            }
        }
    }

    fn protocol() -> (Transys, Lit) {
        let mut ts = Transys::new();
        let x = ts.new_var();
        ts.add_input(x);
        let y = ts.new_var();
        ts.add_input(y);
        let failed = ts.new_var();
        let live = !failed.lit();
        let one = ts.rel.new_xor(x.lit(), y.lit());
        let active = ts.rel.new_and([live, one]);
        ts.add_latch(failed, Some(Lit::FALSE), !active);
        let p = ts.new_var();
        let q = ts.new_var();
        ts.add_latch(p, Some(Lit::FALSE), x.lit());
        ts.add_latch(q, Some(Lit::FALSE), y.lit());
        let bad = ts.rel.new_and([live, p.lit(), q.lit()]);
        ts.bad.push(bad);
        (ts, live)
    }

    #[test]
    fn exclusive_actions_have_a_closed_set_and_a_lifted_proof() {
        let (mut ts, live) = protocol();
        assert_eq!(exclusive(&ts), Some(live));
        let m = Machine::compile(&ts, live).unwrap();
        assert!(explore(&ts, &m, &|| true).is_none());
        let states = explore(&ts, &m, &|| false).unwrap();
        assert_eq!(states, vec![0, 2, 4]);
        let proof = Closure::new(states, &ts, &m, live).proof(&ts).proof;
        let mut s = CaDiCaL::new();
        proof.load_trans(&mut s, true);
        for bits in 0..8 {
            let mut a = ts
                .latch()
                .enumerate()
                .map(|(j, v)| v.lit().not_if(bits >> j & 1 == 0))
                .collect::<Vec<_>>();
            a.push(proof.bad[0]);
            assert_eq!(s.solve_limited(&a, 1000), Some(bits == 6));
        }
        ts.bad[0] = ts.latch[1].lit();
        let m = Machine::compile(&ts, live).unwrap();
        assert!(explore(&ts, &m, &|| false).is_none());
    }

    #[test]
    fn reject_nonexclusive_or_recoverable_transitions() {
        let (mut ts, live) = protocol();
        let both = ts.rel.new_or(ts.input.iter().map(|v| v.lit()));
        let allowed = ts.rel.new_and([live, both]);
        ts.next.insert(live.var(), !allowed);
        assert_eq!(exclusive(&ts), None);
        let single = ts.rel.new_xor(ts.input[0].lit(), ts.input[1].lit());
        ts.next.insert(live.var(), !single);
        assert_eq!(exclusive(&ts), None);
    }

    #[test]
    fn closure_spans_multiple_batches_and_diagram_levels() {
        let mut ts = Transys::new();
        let failed = ts.new_var();
        let mut some = Lit::FALSE;
        let mut many = Lit::FALSE;
        let mut latches = Vec::new();
        for _ in 0..65 {
            let x = ts.new_var();
            ts.add_input(x);
            let overlap = ts.rel.new_and([some, x.lit()]);
            many = ts.rel.new_or([many, overlap]);
            some = ts.rel.new_or([some, x.lit()]);
            let v = ts.new_var();
            ts.add_latch(v, Some(Lit::FALSE), x.lit());
            latches.push(v.lit());
        }
        let live = !failed.lit();
        let active = ts.rel.new_and([live, some, !many]);
        ts.add_latch(failed, Some(Lit::FALSE), !active);
        for _ in 0..447 {
            let v = ts.new_var();
            ts.add_latch(v, Some(Lit::TRUE), v.lit());
        }
        let bad = ts.rel.new_and([live, latches[2], latches[3]]);
        ts.bad.push(bad);
        let closed = prove(&ts, || false).unwrap();
        assert_eq!(closed.states.len(), 66 * 9);
        let proof = closed.proof(&ts).proof;
        let mut s = CaDiCaL::new();
        proof.load_trans(&mut s, true);
        for row in closed.states.chunks_exact(9) {
            let mut a = ts
                .latch()
                .enumerate()
                .map(|(i, v)| v.lit().not_if(row[i / 64] >> (i % 64) & 1 == 0))
                .collect::<Vec<_>>();
            a.push(proof.bad[0]);
            assert_eq!(s.solve_limited(&a, 10000), Some(false));
        }
        // This pair does not trigger the original property, but is outside
        // the exact set. Its two set bits lie in different words.
        assert_eq!(
            s.solve_limited(&[live, latches[0], latches[64], !proof.bad[0]], 10000),
            Some(false)
        );
        ts.bad[0] = ts.input[0].lit();
        assert!(prove(&ts, || false).is_none());
    }
}
