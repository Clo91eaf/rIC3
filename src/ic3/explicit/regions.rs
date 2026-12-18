//! Search on data changes, closing over control moves before enqueueing.
//! The final path is expanded back into single transitions for concrete replay.
mod bridge;
mod single;
use super::{Costs, Encoding, INF, Move, State, matching::Matching};
use giputils::hash::GHashMap;
use std::collections::{BinaryHeap, VecDeque};

#[derive(Clone, Copy, Default)]
pub(super) struct Region([u64; 6]); // Encoding::infer accepts up to 384 latches.
impl Region {
    pub(super) fn has(&self, i: usize) -> bool {
        self.0[i / 64] >> (i % 64) & 1 == 1
    }
    fn add(&mut self, i: usize) {
        self.0[i / 64] |= 1 << (i % 64);
    }
    pub(super) fn merge(&mut self, other: Self) {
        for (x, y) in self.0.iter_mut().zip(other.0) {
            *x |= y;
        }
    }
}

pub(super) fn flood((i, z): State, actions: &[Vec<Move>], next: &mut Vec<State>) -> Region {
    let mut seen = Region::default();
    seen.add(i);
    let mut stack = [0usize; 384];
    stack[0] = i;
    let mut p = 1;
    while p > 0 {
        p -= 1;
        let u = stack[p];
        for a in &actions[u] {
            if z & a.clear != 0 || z & a.set != a.set {
                continue;
            }
            if a.flip != 0 {
                next.push((a.to, z ^ a.flip));
            } else if !seen.has(a.to) {
                seen.add(a.to);
                stack[p] = a.to;
                p += 1;
            }
        }
    }
    seen
}

// Charge one for a data move and zero for a control-only move. Even
// with only one data bit set, consecutive moves may be incompatible.
fn distances(enc: &Encoding) -> Vec<Vec<i32>> {
    let n = enc.data.len();
    let mut d = vec![vec![INF; n]; n];
    for (i, row) in d.iter_mut().enumerate() {
        let mut q = VecDeque::new();
        let mut seen = vec![0u128; enc.forward.len()];
        for &c in &enc.control {
            q.push_back((c, i, 0));
        }
        while let Some((c, b, j)) = q.pop_front() {
            let z = 1u128 << b;
            if seen[c] & z != 0 {
                continue;
            }
            seen[c] |= z;
            row[b] = row[b].min(j);
            for a in &enc.forward[c] {
                if z & a.set != a.set || z & a.clear != 0 {
                    continue;
                }
                if a.flip == 0 {
                    q.push_front((a.to, b, j));
                } else {
                    q.push_back((a.to, (z ^ a.flip).trailing_zeros() as usize, j + 1));
                }
            }
        }
    }
    d
}

#[derive(Default)]
struct Side {
    open: BinaryHeap<(i32, i32, usize)>,
    seen: GHashMap<u128, Region>,
    nodes: Vec<(State, usize)>,
    matching: Vec<Matching>,
}
impl Side {
    fn seed(&mut self, state: State, costs: &Costs) {
        self.matching.push(costs.build(state.1));
        let id = self.nodes.len();
        self.open.push((0, 0, id));
        self.nodes.push((state, id));
    }
    fn masks(&self, mut id: usize) -> Vec<u128> {
        let mut result = vec![];
        loop {
            let ((_, z), parent) = self.nodes[id];
            result.push(z);
            if id == parent {
                return result;
            }
            id = parent;
        }
    }
}

// For the chosen sequence of data assignments, recover the concrete
// control steps. A layer contains every control reachable before the
// next change of data, with one predecessor for each.
fn expand(enc: &Encoding, start: State, goals: &[State], masks: &[u128]) -> Option<Vec<State>> {
    if masks.first() != Some(&start.1) || masks.len() > 10000 {
        return None;
    }
    let n = enc.forward.len();
    let mut parent = vec![usize::MAX; n * masks.len()];
    let mut q = VecDeque::from([start.0]);
    parent[start.0] = start.0;
    while let Some(id) = q.pop_front() {
        let (k, i) = (id / n, id % n);
        let z = masks[k];
        if k + 1 == masks.len() && goals.contains(&(i, z)) {
            let mut path = vec![];
            let mut p = id;
            loop {
                path.push((p % n, masks[p / n]));
                if p == start.0 {
                    break;
                }
                p = parent[p];
            }
            path.reverse();
            return Some(path);
        }
        for a in &enc.forward[i] {
            if z & a.clear != 0 || z & a.set != a.set {
                continue;
            }
            let j = k + usize::from(a.flip != 0);
            if masks.get(j) != Some(&(z ^ a.flip)) {
                continue;
            }
            let to = j * n + a.to;
            if parent[to] == usize::MAX {
                parent[to] = id;
                q.push_back(to);
            }
        }
    }
    None
}

pub(super) fn search(
    enc: &Encoding,
    start: State,
    goals: &[State],
    interrupted: impl Fn() -> bool,
) -> Option<Vec<State>> {
    // The two frontiers normally meet on a data change. If no change
    // is needed, the control closure alone may reach the goal.
    if goals.iter().any(|g| g.1 == start.1)
        && let Some(path) = expand(enc, start, goals, &[start.1])
    {
        return Some(path);
    }
    let dist = distances(enc);
    if start.1.count_ones() > 16
        && let Some(path) = bridge::search(enc, start, goals, &dist, &interrupted)
    {
        return Some(path);
    }
    let path = explore(enc, start, goals, &dist, Search::Basic, &interrupted);
    if path.is_some() || interrupted() || enc.data.len() < 17 {
        return path;
    }
    // A remote initial state with many set bits can be a poor guide for
    // reverse search. Aim for a mobile state in the forward perimeter.
    let mode = if start.1.count_ones() > 16 {
        Search::Meeting
    } else {
        Search::Projected
    };
    explore(enc, start, goals, &dist, mode, &interrupted).or_else(|| {
        if mode != Search::Meeting || interrupted() {
            return None;
        }
        single::search(enc, start, goals, &dist, 4096, &interrupted)
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Search {
    Basic,
    Projected,
    Meeting,
}

// Optimistically remove every bit that could be moved, even if the
// moves conflict. A remaining bit outside the target makes this state
// a poor choice to guide the other frontier.
fn frozen((i, mut z): State, target: u128, actions: &[Vec<Move>], moves: &mut Vec<State>) -> bool {
    while z & !target != 0 {
        moves.clear();
        flood((i, z), actions, moves);
        let mobile = moves.iter().fold(0, |mask, &(_, y)| mask | (z & !y));
        if mobile == 0 {
            return true;
        }
        z &= !mobile;
    }
    false
}

fn meeting_target(
    nodes: &[(State, usize)],
    enc: &Encoding,
    start: State,
    target: u128,
    stop: &impl Fn() -> bool,
) -> Option<State> {
    let mut best = None;
    let mut moves = Vec::new();
    for (idx, &(state @ (i, z), _)) in nodes.iter().enumerate() {
        if idx % 1024 == 0 && stop() {
            return None;
        }
        // Stay close to the seed so that many different forward paths
        // can still connect to a nearby reverse state.
        if (z & !start.1).count_ones() > 6 {
            continue;
        }
        moves.clear();
        let region = flood(state, &enc.forward, &mut moves);
        let mobile = moves.iter().fold(0, |mask, &(_, y)| mask | (z & !y));
        let score = region.0.iter().map(|w| w.count_ones()).sum::<u32>() + 3 * mobile.count_ones();
        let key = (score, i, z);
        if best.is_none_or(|old| key > old) && !frozen(state, target, &enc.forward, &mut moves) {
            best = Some(key);
        }
    }
    best.map(|(_, i, z)| (i, z))
}

fn explore(
    enc: &Encoding,
    start: State,
    goals: &[State],
    dist: &[Vec<i32>],
    mode: Search,
    interrupted: &impl Fn() -> bool,
) -> Option<Vec<State>> {
    let target = goals.first()?.1;
    let mut front = Side::default();
    let forward_cost = Costs::new(dist, target, false);
    front.seed(start, &forward_cost);
    let mut rear = Side::default();
    let mut origin = start;
    let mut backward_cost = Costs::new(dist, start.1, true);
    let (steps, perimeter, mut random) = match mode {
        Search::Basic => (150_000, 1_000, 194u64),
        Search::Projected => (450_000, 20_000, 21u64),
        Search::Meeting => (150_000, 25_000, 21u64),
    };
    let mut tables = if mode == Search::Meeting {
        super::projection::tables(enc, &enc.backward, goals[0], interrupted)?
    } else {
        Vec::new()
    };
    let mut next = Vec::with_capacity(128);
    let mut moves = Vec::with_capacity(64);
    for step in 0..steps {
        if interrupted() || front.nodes.len() + rear.nodes.len() > 800000 {
            return None;
        }
        // Build a small forward perimeter, then search back from the goals.
        let reverse = step >= perimeter || front.open.is_empty();
        if reverse && rear.nodes.is_empty() {
            if mode == Search::Meeting {
                origin = meeting_target(&front.nodes, enc, start, target, interrupted)?;
                backward_cost = Costs::new(dist, origin.1, true);
            }
            if mode != Search::Basic {
                drop(tables);
                tables = super::projection::tables(enc, &enc.forward, origin, interrupted)?;
            }
            for &g in goals {
                rear.seed(g, &backward_cost);
            }
        }
        let (s, other, act, goal, costs) = if reverse {
            (&mut rear, &front, &enc.backward, origin.1, &backward_cost)
        } else {
            (&mut front, &rear, &enc.forward, target, &forward_cost)
        };
        let (_, neg, id) = s.open.pop()?;
        next.clear();
        let state = s.nodes[id].0;
        flood(state, act, &mut next);
        'candidate: for &(j, x) in &next {
            if s.seen.get(&x).is_some_and(|r| r.has(j)) {
                continue;
            }
            let matching = costs.update(s.matching[id], state.1, x);
            let cost = matching.cost;
            if cost >= INF {
                continue;
            }
            moves.clear();
            let region = flood((j, x), act, &mut moves);
            s.seen.entry(x).or_default().merge(region);
            if reverse
                && (other.seen.get(&x).is_some_and(|r| r.has(j))
                    || x == start.1 && region.has(start.0))
            {
                for (idx, _) in other
                    .nodes
                    .iter()
                    .enumerate()
                    .filter(|(_, ((_, z), _))| *z == x)
                {
                    let mut masks = other.masks(idx);
                    masks.reverse();
                    masks.extend(s.masks(id));
                    if let Some(path) = expand(enc, start, goals, &masks) {
                        return Some(path);
                    }
                }
            }
            if moves.is_empty() {
                continue;
            }
            // Favor mobile states on plateaus. Small deterministic perturbations
            // keep the queue from settling on one order for interchangeable moves.
            let diff = (goal & !x).count_ones() as i32;
            random ^= random << 13;
            random ^= random >> 7;
            random ^= random << 17;
            // Overlapping projections may count the same move. Use their
            // maximum to supplement the independent matching estimate.
            let mut projected = 0;
            for table in &tables {
                let Some(distance) = table.cost((j, x)) else {
                    continue 'candidate;
                };
                projected = projected.max(distance);
            }
            let mut key = -10 * cost - 8 * diff + moves.len() as i32 + (random % 32) as i32;
            if reverse {
                key -= if mode == Search::Meeting { 6 } else { 8 } * projected;
            } else if mode == Search::Meeting {
                key += 40 * neg;
            }
            s.open.push((key, neg - 1, s.nodes.len()));
            s.nodes.push(((j, x), id));
            s.matching.push(matching);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn restore_control_steps_in_both_directions() {
        let mut enc = Encoding {
            input_order: vec![],
            control: (0..6).collect(),
            data: vec![6, 7, 8],
            forward: vec![vec![]; 9],
            backward: vec![vec![]; 9],
        };
        for (i, from, to) in [(0, 0, 0), (1, 1, 2), (2, 0, 0), (3, 2, 4), (4, 0, 0)] {
            let flip = from | to;
            enc.forward[i].push(Move {
                to: i + 1,
                set: from,
                clear: to,
                flip,
            });
            enc.backward[i + 1].push(Move {
                to: i,
                set: to,
                clear: from,
                flip,
            });
        }
        let start = (0, 1);
        let goals = [(5, 4)];
        assert_eq!(distances(&enc)[0][2], 2);
        let expected = vec![(0, 1), (1, 1), (2, 2), (3, 2), (4, 4), (5, 4)];
        assert_eq!(search(&enc, start, &goals, || false).unwrap(), expected);
        for mode in [Search::Projected, Search::Meeting] {
            let path = explore(&enc, start, &goals, &distances(&enc), mode, &|| false);
            assert_eq!(path.unwrap(), expected);
        }
        // Bit zero cannot move from this control position, even after removing bit one.
        assert!(!frozen((2, 2), 4, &enc.forward, &mut Vec::new()));
        assert!(frozen((2, 3), 4, &enc.forward, &mut Vec::new()));
        assert!(search(&enc, start, &goals, || true).is_none());
        enc.forward[2].clear();
        assert!(expand(&enc, start, &goals, &[1, 2, 4]).is_none());
        assert_eq!(distances(&enc)[0][2], INF);
    }
}
