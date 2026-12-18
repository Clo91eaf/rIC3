//! Project the inferred moves onto overlapping sets of data bits. Each
//! projection relaxes guards on hidden bits, so it can rule out a suffix
//! during witness search. It never establishes safety of the circuit.
use super::{Encoding, Move, State, bits};
use std::collections::{BTreeSet, VecDeque};

const WIDTH: usize = 17;
const TABLES: usize = 8;
const UNSEEN: u8 = u8::MAX;

pub(super) struct Projection {
    mask: u128,
    control: Vec<usize>,
    stride: usize,
    distance: Vec<u8>,
}

fn pack(z: u128, mask: u128) -> usize {
    bits(mask)
        .enumerate()
        .fold(0, |p, (out, i)| p | ((((z >> i) & 1) as usize) << out))
}

impl Projection {
    pub(super) fn cost(&self, (i, z): State) -> Option<i32> {
        let d = self.distance[pack(z, self.mask) * self.stride + self.control[i]];
        (d != UNSEEN).then_some(i32::from(d))
    }

    fn build(
        enc: &Encoding,
        actions: &[Vec<Move>],
        start: State,
        mask: u128,
        stop: &impl Fn() -> bool,
    ) -> Option<Self> {
        // Collapse mutually traversable control edges unaffected by the
        // visible bits. Other control edges can still be taken at zero cost.
        let mut control = vec![usize::MAX; actions.len()];
        let mut stride = 0usize;
        for &root in &enc.control {
            if control[root] != usize::MAX {
                continue;
            }
            let mut stack = vec![root];
            control[root] = stride;
            while let Some(i) = stack.pop() {
                for a in &actions[i] {
                    if (a.clear | a.flip) & mask == 0
                        && control[a.to] == usize::MAX
                        && actions[a.to]
                            .iter()
                            .any(|b| b.to == i && (b.clear | b.flip) & mask == 0)
                    {
                        stack.push(a.to);
                        control[a.to] = stride;
                    }
                }
            }
            stride += 1;
        }
        let size = stride.checked_shl(mask.count_ones())?;
        if size > 1 << 22 {
            return None;
        }
        let mut edges = vec![Vec::new(); stride];
        for &i in &enc.control {
            let from = control[i];
            for a in &actions[i] {
                let to = control[a.to];
                let flip = pack(a.flip, mask);
                let edge = (to, pack(a.set, mask), pack(a.clear, mask), flip);
                if (from != to || flip != 0) && !edges[from].contains(&edge) {
                    edges[from].push(edge);
                }
            }
        }
        // 0-1 BFS. Saturate long distances below the sentinel so an
        // expensive path is never mistaken for an unreachable state.
        let mut distance = vec![UNSEEN; size];
        let z = pack(start.1, mask);
        let root = control[start.0];
        distance[z * stride + root] = 0;
        let mut queue = VecDeque::from([(root, z, 0u8)]);
        let mut work = 0;
        while let Some((c, z, d)) = queue.pop_front() {
            if work % 4096 == 0 && stop() {
                return None;
            }
            work += 1;
            if distance[z * stride + c] < d {
                continue;
            }
            for &(to, set, clear, flip) in &edges[c] {
                if z & set != set || z & clear != 0 {
                    continue;
                }
                let y = z ^ flip;
                let next = (d + u8::from(flip != 0)).min(UNSEEN - 1);
                let value = &mut distance[y * stride + to];
                if *value <= next {
                    continue;
                }
                *value = next;
                if flip == 0 {
                    queue.push_front((to, y, next));
                } else {
                    queue.push_back((to, y, next));
                }
            }
        }
        Some(Self {
            mask,
            control,
            stride,
            distance,
        })
    }
}

pub(super) fn tables(
    enc: &Encoding,
    actions: &[Vec<Move>],
    start: State,
    stop: &impl Fn() -> bool,
) -> Option<Vec<Projection>> {
    // Prefer bits used in the same move, then select overlapping groups
    // with few edges to hidden bits and good coverage of the initial state.
    let mut neighbors = vec![0u128; enc.data.len()];
    for a in actions.iter().flatten() {
        let affected = a.clear | a.flip;
        for i in bits(affected) {
            neighbors[i] |= affected;
        }
    }
    let mut pool = BTreeSet::new();
    for i in 0..neighbors.len() {
        // Bits hidden by a previous projection have no moves or guards.
        // A singleton table for such a bit would waste a table slot.
        if neighbors[i] == 0 {
            continue;
        }
        let mut z = 1u128 << i;
        for _ in 1..WIDTH {
            let adjacent = bits(z).fold(0, |mask, j| mask | neighbors[j]) & !z;
            let Some(j) = bits(adjacent).max_by_key(|&j| {
                4 * (neighbors[j] & z).count_ones() as i32 - (neighbors[j] & !z).count_ones() as i32
            }) else {
                break;
            };
            z |= 1 << j;
        }
        pool.insert(z);
    }
    let mut result = Vec::<Projection>::new();
    let mut covered = 0u128;
    for _ in 0..TABLES {
        let Some(&mask) = pool.iter().max_by_key(|&&z| {
            let border: u32 = bits(z).map(|i| (neighbors[i] & !z).count_ones()).sum();
            let overlap = result
                .iter()
                .map(|p| (z & p.mask).count_ones())
                .max()
                .unwrap_or(0);
            3 * ((z & !covered).count_ones() + (z & start.1).count_ones()) as i32
                - border as i32
                - 2 * overlap as i32
        }) else {
            break;
        };
        pool.remove(&mask);
        covered |= mask;
        result.push(Projection::build(enc, actions, start, mask, stop)?);
    }
    Some(result)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hidden_moves_are_free_and_visible_guards_survive() {
        let mut enc = Encoding {
            input_order: vec![],
            control: (0..5).collect(),
            data: (5..133).collect(),
            forward: vec![vec![]; 133],
            backward: vec![vec![]; 133],
        };
        let high = 1u128 << 127;
        for (i, to, set, clear) in [
            (0, 1, 0, 2),
            (1, 0, 0, 2),
            (1, 2, 2, 4),
            (2, 3, high, 1),
            (3, 4, 0, 1),
        ] {
            enc.forward[i].push(Move {
                to,
                set,
                clear,
                flip: if set == 0 { 0 } else { set | clear },
            });
        }
        let start = (0, high);
        let p = Projection::build(&enc, &enc.forward, start, high | 1, &|| false).unwrap();
        assert_eq!(p.control[0], p.control[1]);
        assert_eq!(p.cost((2, high | 2)), Some(0));
        assert_eq!(p.cost((3, 1)), Some(1));
        assert_eq!(p.cost((4, 1)), None);
        let full = Projection::build(&enc, &enc.forward, start, high | 7, &|| false).unwrap();
        assert_eq!(full.cost((2, high)), None);
        assert!(tables(&enc, &enc.forward, start, &|| true).is_none());
    }
}
