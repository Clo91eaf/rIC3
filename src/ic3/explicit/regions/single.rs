//! Move one set bit at a time while all other data bits stay fixed.
//! Build a reverse frontier first. Its closest state guides a forward
//! search, which can meet any state on that frontier.
use super::{Costs, Encoding, INF, Region, Side, State, expand, flood, frozen};
use std::collections::VecDeque;

pub(super) fn search(
    enc: &Encoding,
    start: State,
    goals: &[State],
    dist: &[Vec<i32>],
    expansions: usize,
    stop: &impl Fn() -> bool,
) -> Option<Vec<State>> {
    let mut rear = Side::default();
    let mut target = start.1;
    let mut pending = VecDeque::new();
    let mut first = vec![];
    let mut moves = vec![];
    let mut choices = vec![];
    let mut tmp = vec![];
    let mut reached = vec![Region::default(); enc.data.len()];
    for reverse in [true, false] {
        let actions = if reverse { &enc.backward } else { &enc.forward };
        let costs = Costs::new(dist, target, reverse);
        let mut side = Side::default();
        if reverse {
            for &g in goals {
                side.seed(g, &costs);
            }
        } else {
            side.seed(start, &costs);
        }
        let mut closest = (INF, u32::MAX);
        let mut meeting = None;
        let mut random = 17u64;
        for _ in 0..expansions {
            if stop() || side.nodes.len() >= 600_000 {
                break;
            }
            let Some((_, depth, id)) = side.open.pop() else {
                break;
            };
            let state = side.nodes[id].0;
            first.clear();
            flood(state, actions, &mut first);
            let mut tried = 0;
            for &(_, mask) in &first {
                let bit = state.1 & !mask;
                if !bit.is_power_of_two() || tried & bit != 0 {
                    continue;
                }
                tried |= bit;
                let fixed = state.1 ^ bit;
                reached.fill(Region::default());
                pending.push_back(id);
                while let Some(p) = pending.pop_front() {
                    if stop() || side.nodes.len() >= 650_000 {
                        return None;
                    }
                    let q = side.nodes[p].0;
                    let b = (q.1 ^ fixed).trailing_zeros() as usize;
                    if reached[b].has(q.0) {
                        continue;
                    }
                    moves.clear();
                    reached[b].merge(flood(q, actions, &mut moves));
                    for &next @ (j, x) in &moves {
                        if x & fixed != fixed || !(x ^ fixed).is_power_of_two() {
                            continue;
                        }
                        let dest = (x ^ fixed).trailing_zeros() as usize;
                        if reached[dest].has(j) {
                            continue;
                        }
                        // Moving the same bit several times changes just
                        // one row relative to the start of this expansion.
                        // It may even return to its original position.
                        let m = if x == state.1 {
                            side.matching[id]
                        } else {
                            costs.update(side.matching[id], state.1, x)
                        };
                        if m.cost >= INF {
                            continue;
                        }
                        let k = side.nodes.len();
                        side.nodes.push((next, p));
                        side.matching.push(m);
                        pending.push_back(k);
                        if side.seen.get(&x).is_some_and(|r| r.has(j)) {
                            continue;
                        }
                        choices.clear();
                        let region = flood(next, actions, &mut choices);
                        side.seen.entry(x).or_default().merge(region);
                        if reverse && x == start.1 && region.has(start.0) {
                            return expand(enc, start, goals, &side.masks(k));
                        }
                        if !reverse && rear.seen.get(&x).is_some_and(|r| r.has(j)) {
                            // Control moves may be directed. Restore all
                            // intermediate moves, even inside a group.
                            for (u, &((_, z), _)) in rear.nodes.iter().enumerate() {
                                if z != x {
                                    continue;
                                }
                                let mut path = side.masks(k);
                                path.reverse();
                                path.extend(rear.masks(u).into_iter().skip(1));
                                if let Some(trace) = expand(enc, start, goals, &path) {
                                    return Some(trace);
                                }
                            }
                        }
                        if choices.is_empty() || frozen(next, target, actions, &mut tmp) {
                            continue;
                        }
                        let diff = (target & !x).count_ones();
                        if (m.cost, diff) < closest {
                            closest = (m.cost, diff);
                            meeting = Some(x);
                        }
                        let mobile = choices
                            .iter()
                            .fold(0, |a, &(_, y)| a | (x & !y))
                            .count_ones() as i32;
                        random ^= random << 13;
                        random ^= random >> 7;
                        random ^= random << 17;
                        // Reward room to maneuver on the long reverse
                        // search. Close the remaining gap more greedily.
                        let score = if reverse {
                            let controls =
                                region.0.iter().map(|w| w.count_ones() as i32).sum::<i32>();
                            -5 * m.cost - 5 * diff as i32
                                + 4 * mobile
                                + controls
                                + depth
                                + (random % 40) as i32
                        } else {
                            -12 * m.cost - 16 * diff as i32 + mobile + (random % 20) as i32
                        };
                        side.open.push((score, depth - 1, k));
                    }
                }
            }
        }
        if !reverse || stop() {
            return None;
        }
        target = meeting?;
        // Only reachability and parent links are needed at the join.
        rear.nodes = side.nodes;
        rear.seen = side.seen;
    }
    None
}

#[cfg(test)]
mod tests {
    use super::super::{Move, distances};
    use super::*;

    #[test]
    fn meet_after_two_chains_and_restore_the_control_move() {
        let mut enc = Encoding {
            input_order: vec![],
            control: (0..6).collect(),
            data: (6..13).collect(),
            forward: vec![vec![]; 6],
            backward: vec![vec![]; 6],
        };
        for (i, (a, b)) in [(1, 2), (2, 4), (0, 0), (16, 32), (32, 64)]
            .into_iter()
            .enumerate()
        {
            enc.forward[i].push(Move {
                to: i + 1,
                set: a,
                clear: b,
                flip: a | b,
            });
            enc.backward[i + 1].push(Move {
                to: i,
                set: b,
                clear: a,
                flip: a | b,
            });
        }
        let dist = distances(&enc);
        let start = (0, 17);
        let goals = [(5, 68)];
        // Each direction gets only one expansion. The control move
        // separates two runs moving different bits.
        let path = search(&enc, start, &goals, &dist, 1, &|| false).unwrap();
        assert_eq!(path, [(0, 17), (1, 18), (2, 20), (3, 20), (4, 36), (5, 68)]);
        assert!(search(&enc, start, &goals, &dist, 1, &|| true).is_none());
        // A spurious backward edge must not permit a concrete trace.
        enc.forward[4].clear();
        assert!(search(&enc, start, &goals, &dist, 1, &|| false).is_none());
    }
}
