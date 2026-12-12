//! Minimum-cost assignments between the set bits of two masks. A control
//! move leaves the assignment unchanged. A data move replaces a single
//! row, so a single Hungarian augmentation suffices to repair it.

use super::{INF, bits};

const MAX_BITS: usize = 32; // explicit_cex bounds the number of set bits.
const EMPTY: u8 = u8::MAX; // A data bit index is at most 127.

#[derive(Clone, Copy)]
pub(super) struct Matching {
    rows: [u8; MAX_BITS],
    potential: [i32; MAX_BITS],
    pub cost: i32,
}

pub(super) struct Costs {
    matrix: Vec<[i32; MAX_BITS]>,
    n: usize,
}

impl Costs {
    // Columns are fixed for the entire search. In the backward search
    // they denote sources, so transpose the directed distance table.
    pub fn new(dist: &[Vec<i32>], goal: u128, reverse: bool) -> Self {
        let n = goal.count_ones() as usize;
        assert!(n <= MAX_BITS);
        let mut matrix = vec![[INF; MAX_BITS]; dist.len()];
        for (k, j) in bits(goal).enumerate() {
            for i in 0..dist.len() {
                matrix[i][k] = if reverse { dist[j][i] } else { dist[i][j] };
            }
        }
        Self { matrix, n }
    }

    pub fn build(&self, mask: u128) -> Matching {
        let mut m = Matching {
            rows: [EMPTY; MAX_BITS],
            potential: [0; MAX_BITS],
            cost: 0,
        };
        if mask.count_ones() as usize != self.n {
            m.cost = INF;
            return m;
        }
        for bit in bits(mask) {
            self.augment(&mut m, bit);
            if m.cost >= INF {
                break;
            }
        }
        m
    }

    pub fn update(&self, mut m: Matching, old: u128, new: u128) -> Matching {
        if m.cost >= INF {
            return self.build(new);
        }
        debug_assert_eq!((old & !new).count_ones(), 1);
        debug_assert_eq!((new & !old).count_ones(), 1);
        let removed = (old & !new).trailing_zeros() as usize;
        let added = (new & !old).trailing_zeros() as usize;
        let col = m.rows[..self.n]
            .iter()
            .position(|&x| x as usize == removed)
            .unwrap();
        // Every matched edge is tight. Subtract just the removed row's
        // dual variable, keeping the column potential even while unmatched.
        m.cost -= self.matrix[removed][col] - m.potential[col];
        m.rows[col] = EMPTY;
        self.augment(&mut m, added);
        // A common shift preserves all reduced costs in a full matching.
        // Normalize to prevent drift along long chains of moves.
        let largest = *m.potential[..self.n].iter().max().unwrap();
        for v in &mut m.potential[..self.n] {
            *v -= largest;
        }
        m
    }

    fn augment(&self, m: &mut Matching, mut row: usize) {
        let mut left = (1u64 << self.n) - 1;
        let mut distance = [i32::MAX; MAX_BITS];
        let mut parent = [EMPTY; MAX_BITS];
        let mut source = [EMPTY; MAX_BITS];
        let mut prev = EMPTY;
        let mut offset = 0;
        loop {
            let mut remaining = left;
            let mut col = 0;
            let mut delta = i32::MAX;
            let costs = &self.matrix[row];
            while remaining != 0 {
                let j = remaining.trailing_zeros() as usize;
                remaining &= remaining - 1;
                let candidate = offset + costs[j] - m.potential[j];
                if candidate < distance[j] {
                    distance[j] = candidate;
                    parent[j] = prev;
                    source[j] = row as u8;
                }
                if distance[j] < delta || (distance[j] == delta && m.rows[j] == EMPTY) {
                    delta = distance[j];
                    col = j;
                }
            }
            if m.rows[col] == EMPTY {
                m.cost += delta;
                // Apply all dual adjustments at once.
                for (v, &d) in m.potential.iter_mut().zip(&distance[..self.n]) {
                    *v -= (delta - d).max(0);
                }
                loop {
                    m.rows[col] = source[col];
                    if parent[col] == EMPTY {
                        return;
                    }
                    col = parent[col] as usize;
                }
            }
            prev = col as u8;
            left &= !(1u64 << col);
            row = m.rows[col] as usize;
            // The path continues through a tight matched edge at zero
            // reduced cost. Recover that row's dual from this edge.
            offset = delta - self.matrix[row][col] + m.potential[col];
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn exhaustive(table: &Costs, rows: u128) -> i32 {
        if rows == 0 {
            return 0;
        }
        let j = rows.count_ones() as usize - 1;
        bits(rows)
            .map(|i| table.matrix[i][j] + exhaustive(table, rows ^ (1 << i)))
            .min()
            .unwrap()
            .min(INF)
    }

    #[test]
    fn directed_updates_match_all_permutations() {
        let d: Vec<Vec<_>> = (0..8)
            .map(|i| {
                (0..8)
                    .map(|j| match (i * 3 + j * 5 + i * j) % 13 {
                        0..=3 => INF,
                        n => n - 4,
                    })
                    .collect()
            })
            .collect();
        for reverse in [false, true] {
            for goal in [15, 0b1100_0011, 0b1010_1010] {
                let costs = Costs::new(&d, goal, reverse);
                for mask in (0u128..256).filter(|z| z.count_ones() == 4) {
                    let mut curr = mask;
                    let mut m = costs.build(mask);
                    for k in 0..16 {
                        assert_eq!(m.cost.min(INF), exhaustive(&costs, curr));
                        let removed = bits(curr).nth(k % 4).unwrap();
                        let added = bits(!curr & 255).nth(k / 4).unwrap();
                        let next = curr ^ (1 << removed) ^ (1 << added);
                        m = costs.update(m, curr, next);
                        curr = next;
                    }
                }
            }
        }
    }

    #[test]
    fn wide_mask_supports_last_bit_and_complete_reassignment() {
        let mut d = vec![vec![INF; 128]; 128];
        for (i, row) in d.iter_mut().take(32).enumerate() {
            row[i] = 0;
            row[(i + 1) % 32] = 1;
        }
        d[127][0] = 3;
        let mask = (1u128 << 32) - 1;
        let costs = Costs::new(&d, mask, false);
        let m = costs.build(mask);
        assert_eq!(m.cost, 0);
        let next = (mask ^ (1 << 31)) | (1 << 127);
        let m = costs.update(m, mask, next);
        assert_eq!(m.cost, 34);
        assert_eq!(costs.update(m, next, mask).cost, 0);
    }
}
