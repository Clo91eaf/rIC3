//! A sparse destination may still block every control path to the
//! bridge. Guide the backward search to open a route before rewarding
//! transfers. These scores order the search, they never justify pruning.
use super::super::Region;
use super::{GHashMap, Move, Side, State, VecDeque, bits, flood};

pub(super) struct Route<'a> {
    moves: &'a [Vec<Move>],
    distance: &'a [i32],
    weight: [i32; 128],
    goal: u128,
    end: u128,
}

impl<'a> Route<'a> {
    pub(super) fn new(moves: &'a [Vec<Move>], distance: &'a [i32], goal: u128, end: u128) -> Self {
        // A guard on a control edge close to an exit can block many
        // different routes. Measure proximity without the data guards.
        let mut visited = Region::default();
        let mut queue = VecDeque::new();
        for (i, row) in moves.iter().enumerate() {
            if row.iter().any(|a| a.flip.is_power_of_two()) {
                visited.add(i);
                queue.push_back((i, 20i32));
            }
        }
        let mut weight = [0; 128];
        while let Some((i, w)) = queue.pop_front() {
            for a in &moves[i] {
                if a.flip == 0 && !visited.has(a.to) {
                    visited.add(a.to);
                    for b in bits(a.clear) {
                        weight[b] = weight[b].max(w * w);
                    }
                    if w > 1 {
                        queue.push_back((a.to, w - 1));
                    }
                }
            }
        }
        Self {
            moves,
            distance,
            weight,
            goal,
            end,
        }
    }

    // A control-only edge costs one if any of its clear guards is
    // violated. This relaxed 0-1 distance ignores how to clear a bit.
    pub(super) fn blocked(&self, (i, x): State) -> i32 {
        let mut queue = VecDeque::from([(i, 0)]);
        let mut seen = Region::default();
        while let Some((j, d)) = queue.pop_front() {
            if seen.has(j) {
                continue;
            }
            seen.add(j);
            for a in &self.moves[j] {
                if a.flip.is_power_of_two() {
                    return d;
                }
                if a.flip != 0 || seen.has(a.to) {
                    continue;
                }
                if x & a.clear == 0 {
                    queue.push_front((a.to, d));
                } else {
                    queue.push_back((a.to, d + 1));
                }
            }
        }
        0
    }

    pub(super) fn score(
        &self,
        state: State,
        region: Region,
        next: &[State],
        cost: i32,
        random: u64,
    ) -> i32 {
        let x = state.1;
        let remaining = (x.count_ones() - self.end.count_ones()) as i32;
        let total = (self.goal.count_ones() - self.end.count_ones()) as i32;
        let mobile = region.0.iter().map(|v| v.count_ones() as i32).sum::<i32>();
        let diff = (self.end & !x).count_ones() as i32;
        let occupied = (x & self.goal).count_ones() as i32;
        let choices = next.len() as i32;
        // Prefer a bit that can actually make progress toward the exit.
        let near = if remaining == 0 {
            0
        } else {
            next.iter()
                .filter_map(|&(_, z)| {
                    if z & !x == 0 {
                        return Some(0);
                    }
                    let b = (z & !x).trailing_zeros() as usize;
                    let i = (x & !z).trailing_zeros() as usize;
                    (self.distance[b] < self.distance[i]).then_some(self.distance[b])
                })
                .min()
                .unwrap_or(30)
                .min(30)
        };
        let score = if remaining == total {
            let blocked = self.blocked(state);
            let base = mobile - 2 * diff - 3 * cost + 2 * choices;
            if blocked > 0 {
                let pressure = bits(x & self.goal).map(|b| self.weight[b]).sum::<i32>();
                base - 3000 * blocked - 9 * pressure / 32 + 18 * occupied
            } else {
                base - 38 * near - 2 * cost
            }
        } else if remaining > total / 2 {
            // Leave space in the destination while most traffic is pending.
            -64 * occupied - 4 * cost + 2 * choices - 4 * near
        } else {
            // Finish by approaching an arrangement reachable from the start.
            -8 * cost - 16 * near + mobile - 2 * diff
        };
        score - 1300 * remaining + (random % if remaining == total { 45 } else { 32 }) as i32
    }
}

// Search from the initial arrangement on the receiving side without receiving
// any additional bits. Keep separate components when identical data leave different
// sets of control positions accessible.
pub(super) fn prefix(
    front: &mut Side,
    index: &mut GHashMap<u128, Vec<usize>>,
    actions: &[Vec<Move>],
    start: State,
    stop: &impl Fn() -> bool,
) -> Option<()> {
    front.nodes.push((start, 0));
    let mut moves = Vec::new();
    for id in 0..40_000 {
        if stop() || front.nodes.len() > 400_000 {
            return None;
        }
        let Some(&(state, _)) = front.nodes.get(id) else {
            break;
        };
        if front.seen.get(&state.1).is_some_and(|r| r.has(state.0)) {
            continue;
        }
        moves.clear();
        let region = flood(state, actions, &mut moves);
        index.entry(state.1).or_default().push(id);
        front.seen.entry(state.1).or_default().merge(region);
        for &n in &moves {
            if n.1.count_ones() <= start.1.count_ones()
                && !front.seen.get(&n.1).is_some_and(|r| r.has(n.0))
            {
                front.nodes.push((n, id));
            }
        }
    }
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn step(to: usize, set: u128, clear: u128, flip: u128) -> Move {
        Move {
            to,
            set,
            clear,
            flip,
        }
    }

    #[test]
    fn cheapest_control_path_may_take_more_steps() {
        // The direct edge tests bit 0. The alternative tests bits 1 and 2.
        let graph = vec![
            vec![step(3, 0, 1, 0), step(1, 0, 2, 0)],
            vec![step(2, 0, 4, 0)],
            vec![step(3, 0, 0, 0)],
            vec![step(0, 8, 0, 8)],
        ];
        let route = Route::new(&graph, &[0; 4], 15, 0);
        assert_eq!(route.blocked((0, 1)), 0);
        assert_eq!(route.blocked((0, 7)), 1);
        assert_eq!(route.blocked((1, 6)), 1);
        assert_eq!(route.blocked((3, 15)), 0);
    }

    #[test]
    fn prefix_retains_disjoint_controls_and_stops_before_transfer() {
        let graph = vec![
            vec![step(1, 1, 2, 3), step(2, 1, 2, 3)],
            vec![step(3, 0, 4, 4)],
            vec![],
            vec![],
        ];
        let mut front = Side::default();
        let mut index = GHashMap::default();
        prefix(&mut front, &mut index, &graph, (0, 1), &|| false).unwrap();
        assert_eq!(index[&2].len(), 2);
        assert_eq!(index.len(), 2);
        assert_eq!(front.masks(index[&2][1]), [2, 1]);
        assert!(
            prefix(
                &mut Side::default(),
                &mut GHashMap::default(),
                &graph,
                (0, 1),
                &|| true
            )
            .is_none()
        );
    }
}
