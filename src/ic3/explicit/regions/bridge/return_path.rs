//! Temporarily accept bits from the destination, then send everything
//! back. The two phases have different successors even at identical
//! states. All projections here are search heuristics. A successful
//! schedule still needs the full product search and concrete SAT replay.
use super::super::{Region, frozen};
use super::{Encoding, GHashMap, INF, Move, Side, State, VecDeque, bits, flood, restrict};
use std::collections::BinaryHeap;

const WIDTH: u32 = 4;
const MAX_NODES: usize = 500_000;

// Start with the source empty and undo transfers and local moves. For
// each small data mask remember which control positions can drain it.
struct Patterns(GHashMap<u128, Region>);

impl Patterns {
    fn build(actions: &[Vec<Move>], goals: &[State], stop: &impl Fn() -> bool) -> Option<Self> {
        let mut table = GHashMap::<u128, Region>::default();
        let mut stack: Vec<_> = goals.iter().map(|&(i, _)| (i, 0u128)).collect();
        let mut moves = vec![];
        while let Some(state @ (i, z)) = stack.pop() {
            if stop() || table.len() >= MAX_NODES || stack.len() >= MAX_NODES * 4 {
                return None;
            }
            let region = table.entry(z).or_default();
            if region.has(i) {
                continue;
            }
            moves.clear();
            region.merge(flood(state, actions, &mut moves));
            for &(j, x) in &moves {
                if x.count_ones() <= WIDTH && !table.get(&x).is_some_and(|r| r.has(j)) {
                    stack.push((j, x));
                }
            }
        }
        Some(Self(table))
    }

    fn contains(&self, i: usize, z: u128) -> bool {
        self.0.get(&z).is_some_and(|r| r.has(i))
    }

    // Check combinations containing the moved bit. A rejected candidate
    // only prunes this attempt to find a trace.
    fn allows(&self, i: usize, mut rest: u128, selected: u128, n: u32) -> bool {
        if n == 0 {
            return self.contains(i, selected);
        }
        while rest.count_ones() >= n {
            let bit = rest & rest.wrapping_neg();
            rest ^= bit;
            if !self.allows(i, rest, selected | bit, n - 1) {
                return false;
            }
        }
        true
    }
}

struct Storage<'a> {
    receive: Vec<Vec<Move>>,
    send: Vec<Vec<Move>>,
    patterns: Patterns,
    dist: &'a [Vec<i32>],
    boundary: usize,
    peak: u32,
}

impl Storage<'_> {
    fn actions(&self, sending: bool) -> &[Vec<Move>] {
        if sending { &self.send } else { &self.receive }
    }

    // Explore consecutive moves of one bit with all the others fixed.
    // Keep intermediate masks in the parent chain for synchronization.
    fn candidates(
        &self,
        side: &mut Side,
        id: usize,
        sending: bool,
        stop: &impl Fn() -> bool,
    ) -> Option<Vec<(usize, State)>> {
        let state = side.nodes[id].0;
        let mut first = vec![];
        flood(state, self.actions(sending), &mut first);
        let mut result = vec![];
        let mut moved = 0;
        let mut pending = VecDeque::new();
        let mut reached = vec![Region::default(); self.dist.len()];
        let mut moves = vec![];
        // Process existing bits first, then possible transfers into storage.
        for existing in first
            .iter()
            .map(|&(_, x)| state.1 & !x)
            .filter(|&b| b != 0)
            .map(Some)
            .chain((!sending).then_some(None))
        {
            let fixed = if let Some(bit) = existing {
                if moved & bit != 0 || !self.patterns.contains(state.0, bit) {
                    continue;
                }
                moved |= bit;
                pending.push_back((id, state));
                state.1 ^ bit
            } else {
                pending.extend(
                    first
                        .iter()
                        .filter(|&&(_, x)| x.count_ones() > state.1.count_ones())
                        .map(|&q| (id, q)),
                );
                state.1
            };
            reached.fill(Region::default());
            while let Some((parent, q)) = pending.pop_front() {
                if stop() || side.nodes.len() >= MAX_NODES {
                    return None;
                }
                let bit = q.1 ^ fixed;
                let b = bit.trailing_zeros() as usize;
                if reached[b].has(q.0) || !self.patterns.contains(q.0, bit) {
                    continue;
                }
                moves.clear();
                reached[b].merge(flood(q, self.actions(sending), &mut moves));
                // Leave the entrance clear for subsequent transfers.
                if q != state
                    && (existing.is_some()
                        || self.dist[self.boundary][b] >= 5
                        || q.1.count_ones() == self.peak)
                {
                    result.push((parent, q));
                }
                let next = if q == state {
                    id
                } else {
                    side.nodes.push((q, parent));
                    side.nodes.len() - 1
                };
                for &z in &moves {
                    if z.1 & fixed != fixed {
                        continue;
                    }
                    let remaining = z.1 ^ fixed;
                    if remaining == 0 {
                        if sending {
                            result.push((next, z));
                        }
                    } else if remaining.is_power_of_two() {
                        if existing.is_none() {
                            pending.push_back((next, z));
                        } else {
                            pending.push_front((next, z));
                        }
                    }
                }
            }
        }
        Some(result)
    }
}

pub(super) fn schedule(
    enc: &Encoding,
    dist: &[Vec<i32>],
    start: State,
    goals: &[State],
    mask: u128,
    peak: u32,
    stop: &impl Fn() -> bool,
) -> Option<Vec<u128>> {
    let (receive, edge) = restrict(&enc.forward, mask, false);
    if !edge.is_power_of_two() || stop() {
        return None;
    }
    let boundary = edge.trailing_zeros() as usize;
    let storage = Storage {
        receive,
        send: restrict(&enc.forward, mask, true).0,
        patterns: Patterns::build(&restrict(&enc.backward, mask, false).0, goals, stop)?,
        dist,
        boundary,
        peak,
    };
    let mut side = Side::default();
    let initial = start.1 & mask;
    side.nodes.push(((start.0, initial), 0));
    let mut open = BinaryHeap::from([(0i32, 0i32, 0usize, false)]);
    let mut visited = [GHashMap::<u128, Region>::default(), GHashMap::default()];
    let mut moves = vec![];
    let mut tmp = vec![];
    for _ in 0..1000 {
        let (_, depth, id, sending) = open.pop()?;
        for (parent, state @ (i, z)) in storage.candidates(&mut side, id, sending, stop)? {
            let n = z.count_ones();
            let out = sending || n == peak;
            let seen = &mut visited[usize::from(out)];
            if seen.get(&z).is_some_and(|r| r.has(i)) || bits(z).any(|b| dist[b][boundary] >= INF) {
                continue;
            }
            moves.clear();
            let region = flood(state, storage.actions(out), &mut moves);
            seen.entry(z).or_default().merge(region);
            if n == 0 && goals.iter().any(|q| region.has(q.0)) {
                let mut masks = side.masks(parent);
                masks.reverse();
                masks.push(z);
                return Some(masks);
            }
            if moves.is_empty() || frozen(state, 0, &storage.send, &mut tmp) {
                continue;
            }
            let added = z & !side.nodes[parent].0.1;
            if n <= WIDTH {
                if !storage.patterns.contains(i, z) {
                    continue;
                }
            } else if added != 0 && !storage.patterns.allows(i, z ^ added, added, WIDTH - 1) {
                continue;
            }
            let distance = bits(z).map(|b| dist[b][boundary].min(30)).sum::<i32>();
            let mobile = region.0.iter().map(|v| v.count_ones() as i32).sum::<i32>();
            // Initially favor storage away from the entrance with little
            // disturbance to the original arrangement. After reversal,
            // favor successful transfers and a choice of movable bits.
            let key = if out {
                let choices = moves.iter().fold(0, |a, &(_, x)| a | (z & !x)).count_ones() as i32;
                40_000 + 5_000 * (2 * peak - n) as i32 - 4 * distance + mobile + 12 * choices
            } else {
                320 * n as i32 + 4 * mobile - 16 * (initial & !z).count_ones() as i32 + 2 * distance
            };
            open.push((key, depth - 1, side.nodes.len(), out));
            side.nodes.push((state, parent));
        }
    }
    None
}
