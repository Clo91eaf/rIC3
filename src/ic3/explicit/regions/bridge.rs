//! If all goal bits lie on one side of a bridge, try transferring bits
//! across it in one direction only. Both searches run backwards. They
//! ignore guards outside their own side, so the schedules must be joined
//! using the full moves before the ordinary concrete trace check.
mod route;
use super::super::{bits, projection};
use super::{Costs, Encoding, INF, Move, Side, State, flood};
use giputils::hash::GHashMap;
use std::collections::{VecDeque, hash_map::Entry};

fn partition(enc: &Encoding, start: u128, goal: u128, sparse: bool) -> Option<u128> {
    let mut neighbors = vec![0u128; enc.data.len()];
    for a in enc.forward.iter().flatten() {
        for i in bits(a.flip) {
            neighbors[i] |= a.flip;
        }
    }
    let mut cuts = Vec::new();
    let mut most = 0;
    for (i, &row) in neighbors.iter().enumerate() {
        for j in bits(row & !(1 << i)) {
            // Find the component of i without the undirected edge i--j.
            let mut pending = 1u128 << i;
            let mut side = 0;
            while pending != 0 {
                let k = pending.trailing_zeros() as usize;
                side |= 1 << k;
                pending = (pending
                    | if k == i {
                        row & !(1 << j)
                    } else {
                        neighbors[k]
                    })
                    & !side;
            }
            if side & ((1 << j) | goal) != 0 {
                continue;
            }
            let count = (start & side).count_ones();
            let room = enc.data.len() as u32 - side.count_ones();
            if count < 4 || count < most || sparse != (goal.count_ones() * 4 < room * 3) {
                continue;
            }
            if count > most {
                cuts.clear();
                most = count;
            }
            cuts.push(side);
        }
    }
    // Consecutive bridges may describe the same transfer. Prefer a
    // central cut so both projections keep part of the connecting path.
    cuts.sort_by_key(|s| s.count_ones());
    if sparse {
        // Retain one segment on the receiving side for the first transfer.
        cuts.get(cuts.len().saturating_sub(2)).copied()
    } else {
        cuts.get(cuts.len() / 2).copied()
    }
}

// Retain internal moves and one direction across the bridge. A transfer
// becomes an insertion on one side and a deletion on the other.
fn restrict(actions: &[Vec<Move>], mask: u128, remove: bool) -> (Vec<Vec<Move>>, u128) {
    let mut projected = vec![Vec::new(); actions.len()];
    let mut boundary = 0;
    for (out, row) in projected.iter_mut().zip(actions) {
        for a in row {
            let inside = if remove { a.set } else { a.flip ^ a.set };
            if a.flip != 0 && inside & mask == 0 {
                continue;
            }
            boundary |= a.flip & !mask;
            out.push(Move {
                to: a.to,
                set: a.set & mask,
                clear: a.clear & mask,
                flip: a.flip & mask,
            });
        }
    }
    (projected, boundary)
}

fn schedule(
    enc: &Encoding,
    dist: &[Vec<i32>],
    start: State,
    goals: &[State],
    mask: u128,
    sparse: bool,
    stop: &impl Fn() -> bool,
) -> Option<Vec<u128>> {
    // If every set bit must cross the bridge, first explore rearrangements
    // that leave them all on the original side. Use a mobile state to
    // estimate distances, but permit a meeting anywhere in the frontier.
    let transfer_all = start.1 & !mask == 0 && goals.first()?.1 & mask == 0;
    let mut front = Side::default();
    let mut index = GHashMap::default();
    let origin = if transfer_all {
        const LIMIT: usize = 15_000;
        front.nodes.push((start, 0));
        index.insert(start.1, vec![0]);
        let mut moves = Vec::new();
        for id in 0..LIMIT {
            if stop() || front.nodes.len() > 150_000 {
                return None;
            }
            let Some(&(state, _)) = front.nodes.get(id) else {
                break;
            };
            moves.clear();
            flood(state, &enc.forward, &mut moves);
            for &next in &moves {
                if next.1 & !mask == 0
                    && let Entry::Vacant(slot) = index.entry(next.1)
                {
                    slot.insert(vec![front.nodes.len()]);
                    front.nodes.push((next, id));
                }
            }
        }
        let nodes = &front.nodes[..LIMIT.min(front.nodes.len())];
        super::meeting_target(nodes, enc, start, goals[0].1, stop).unwrap_or(start)
    } else {
        start
    };
    let end = origin.1 & mask;
    let init = goals.first()?.1 & mask;
    let remove = init.count_ones() > end.count_ones();
    let (actions, boundary) = restrict(&enc.backward, mask, remove);
    if !boundary.is_power_of_two() {
        return None;
    }
    let boundary = boundary.trailing_zeros() as usize;
    let route = if sparse && remove {
        let route = route::Route::new(&actions, &dist[boundary], init, end);
        // Only pay for this search if the first sampled control region
        // has no unobstructed path to a transfer.
        if route.blocked((goals[0].0, init)) == 0 {
            return None;
        }
        let paths = restrict(&enc.forward, mask, false).0;
        route::prefix(&mut front, &mut index, &paths, (start.0, end), stop)?;
        Some(route)
    } else {
        None
    };
    let tables = if route.is_none() && (remove || transfer_all) {
        let (opposite, _) = restrict(&enc.forward, mask, !remove);
        projection::tables(enc, &opposite, (origin.0, end), stop)?
    } else {
        Vec::new()
    };

    // Give each bit outside this side a distinct placeholder with the
    // distance of the bridge endpoint. Each insertion or deletion then
    // changes exactly one row in the incremental assignment.
    let mut d = dist.to_vec();
    let size = init.count_ones().max(end.count_ones());
    let mut pad = vec![0u128];
    for k in bits(!mask).take(init.count_ones().abs_diff(end.count_ones()) as usize) {
        if k >= d.len() {
            return None;
        }
        pad.push(pad.last()? | (1 << k));
        for b in bits(mask) {
            if remove {
                d[k][b] = dist[boundary][b];
            } else {
                d[b][k] = dist[b][boundary];
            }
        }
    }
    let padded = |x: u128| x | pad[(size - x.count_ones()) as usize];
    let costs = Costs::new(&d, padded(end), true);
    let mut side = Side::default();
    for &(i, z) in goals {
        if z & mask != init {
            continue;
        }
        let id = side.nodes.len();
        side.open.push((0, 0, id));
        side.nodes.push(((i, init), id));
        side.matching.push(costs.build(padded(init)));
        if route.is_some() {
            break;
        }
    }
    let mut next = Vec::new();
    let mut moves = Vec::new();
    let mut random = if sparse { 13u64 } else { 21u64 };
    for _ in 0..65000 {
        if stop() || side.nodes.len() > 400000 {
            return None;
        }
        let (_, neg, id) = side.open.pop()?;
        let state = side.nodes[id].0;
        next.clear();
        flood(state, &actions, &mut next);
        'candidate: for &(j, x) in &next {
            let remaining =
                (x.count_ones() as i32 - end.count_ones() as i32) * if remove { 1 } else { -1 };
            if remaining < 0 || side.seen.get(&x).is_some_and(|r| r.has(j)) {
                continue;
            }
            let m = costs.update(side.matching[id], padded(state.1), padded(x));
            if m.cost >= INF {
                continue;
            }
            moves.clear();
            let region = flood((j, x), &actions, &mut moves);
            if let Some(ids) = index.get(&x) {
                if let Some(&k) = ids.iter().find(|&&k| region.has(front.nodes[k].0.0)) {
                    let mut masks = front.masks(k);
                    masks.reverse();
                    masks.extend(side.masks(id));
                    return Some(masks);
                }
            } else if x == end && region.has(start.0) {
                let mut masks = vec![x];
                masks.extend(side.masks(id));
                return Some(masks);
            }
            side.seen.entry(x).or_default().merge(region);
            if moves.is_empty() {
                continue;
            }
            let mut projected = 0;
            for table in &tables {
                let Some(value) = table.cost((j, x)) else {
                    continue 'candidate;
                };
                projected = projected.max(value);
            }
            random ^= random << 13;
            random ^= random >> 7;
            random ^= random << 17;
            let diff = (end & !x).count_ones() as i32;
            // With a completely empty side, keep room to rearrange bits
            // before inserting more. The matching cost already charges
            // the distance from the bridge for every missing bit.
            let priority = if transfer_all {
                35 * remaining - 10 * diff - 8 * m.cost
            } else {
                -5 * remaining - 8 * diff - 10 * m.cost
            };
            let key = if let Some(route) = &route {
                route.score((j, x), region, &moves, m.cost, random)
            } else {
                -12 * projected + priority + moves.len() as i32 + (random % 32) as i32
            };
            side.open.push((key, neg - 1, side.nodes.len()));
            side.nodes.push(((j, x), id));
            side.matching.push(m);
        }
    }
    None
}

// A control step advances neither schedule. A local move advances one,
// and a transfer must advance both schedules in the very same step.
fn join(
    enc: &Encoding,
    start: State,
    goals: &[State],
    mask: u128,
    left: &[u128],
    right: &[u128],
    stop: &impl Fn() -> bool,
) -> Option<Vec<State>> {
    if left.first()? | right.first()? != start.1 {
        return None;
    }
    let root = (0usize, 0usize, start.0);
    let mut queue = VecDeque::from([root]);
    let mut parents = GHashMap::default();
    parents.insert(root, root);
    while let Some(p @ (i, j, c)) = queue.pop_front() {
        if stop() || parents.len() > 500000 {
            return None;
        }
        let z = left[i] | right[j];
        if i + 1 == left.len() && j + 1 == right.len() && goals.contains(&(c, z)) {
            let mut path = Vec::new();
            let mut v = p;
            loop {
                path.push((v.2, left[v.0] | right[v.1]));
                if v == root {
                    break;
                }
                v = parents[&v];
            }
            path.reverse();
            return Some(path);
        }
        for a in &enc.forward[c] {
            if z & a.clear != 0 || z & a.set != a.set {
                continue;
            }
            let k = i + usize::from(a.flip & mask != 0);
            let l = j + usize::from(a.flip & !mask != 0);
            if k >= left.len() || l >= right.len() || left[k] | right[l] != z ^ a.flip {
                continue;
            }
            let next = (k, l, a.to);
            if let Entry::Vacant(slot) = parents.entry(next) {
                slot.insert(p);
                queue.push_back(next);
            }
        }
    }
    None
}

pub(super) fn search(
    enc: &Encoding,
    start: State,
    goals: &[State],
    dist: &[Vec<i32>],
    stop: &impl Fn() -> bool,
) -> Option<Vec<State>> {
    let goal = goals.first()?.1;
    let (mask, sparse) = if let Some(mask) = partition(enc, start.1, goal, false) {
        (mask, false)
    } else {
        (partition(enc, start.1, goal, true)?, true)
    };
    let all = u128::MAX >> (128 - enc.data.len());
    let right = schedule(enc, dist, start, goals, all & !mask, sparse, stop)?;
    let left = schedule(enc, dist, start, goals, mask, sparse, stop)?;
    join(enc, start, goals, mask, &left, &right, stop)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn network(n: usize) -> Encoding {
        Encoding {
            control: (0..n).collect(),
            data: (n..n + 8).collect(),
            forward: vec![vec![]; n],
            backward: vec![vec![]; n],
        }
    }

    fn edge(enc: &mut Encoding, from: usize, to: usize, a: u128, b: u128) {
        let flip = a | b;
        enc.forward[from].push(Move {
            to,
            set: a,
            clear: b,
            flip,
        });
        enc.backward[to].push(Move {
            to: from,
            set: b,
            clear: a,
            flip,
        });
    }

    #[test]
    fn transfer_from_full_to_empty_component() {
        let mut enc = network(1);
        for i in 0..7 {
            edge(&mut enc, 0, 0, 1 << i, 2 << i);
        }
        let start = (0, 15);
        let goals = [(0, 240)];
        assert_eq!(partition(&enc, 15, 240, false), Some(15));
        let dist = super::super::distances(&enc);
        let path = search(&enc, start, &goals, &dist, &|| false).unwrap();
        assert_eq!(path.first(), Some(&start));
        assert_eq!(path.last(), goals.first());
        assert_eq!(path.len(), 17);
        for pair in path.windows(2) {
            let (a, b) = (pair[0].1, pair[1].1);
            assert_eq!((a & !b) << 1, b & !a);
            assert_eq!(b.count_ones(), 4);
        }
        assert!(search(&enc, start, &goals, &dist, &|| true).is_none());
        edge(&mut enc, 0, 0, 1, 128);
        assert_eq!(partition(&enc, 15, 240, false), None);
    }

    #[test]
    fn restore_local_prefix_before_the_first_transfer() {
        let mut enc = network(1);
        for i in 0..3 {
            edge(&mut enc, 0, 0, 1 << i, 2 << i);
        }
        let dist = super::super::distances(&enc);
        let masks = schedule(&enc, &dist, (0, 1), &[(0, 8)], 7, false, &|| false);
        assert_eq!(masks.unwrap(), [1, 2, 4, 0]);
        assert!(schedule(&enc, &dist, (0, 1), &[(0, 8)], 7, false, &|| true).is_none());
    }

    #[test]
    fn join_respects_control_order_and_atomic_transfer() {
        let mut enc = network(5);
        edge(&mut enc, 0, 1, 4, 8);
        edge(&mut enc, 1, 2, 0, 0);
        edge(&mut enc, 2, 3, 1, 2);
        edge(&mut enc, 3, 4, 2, 4);
        let path = join(
            &enc,
            (0, 5),
            &[(4, 12)],
            3,
            &[1, 2, 0],
            &[4, 8, 12],
            &|| false,
        );
        assert_eq!(path.unwrap(), [(0, 5), (1, 9), (2, 9), (3, 10), (4, 12)]);
        // A hidden guard invalidates an otherwise compatible pair.
        enc.forward[0][0].clear |= 1;
        assert!(
            join(
                &enc,
                (0, 5),
                &[(4, 12)],
                3,
                &[1, 2, 0],
                &[4, 8, 12],
                &|| false
            )
            .is_none()
        );
    }
}
