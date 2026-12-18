//! Project a small arithmetic query onto a bounded word. If fixing the
//! word forces another bit, represent that bit as a Boolean function of
//! the word. Clauses on determined bits can then reject many assignments
//! at once. A free bit never receives an arbitrary default value.
use super::{Lit, Var, idx};
use logicrs::LitVec;

pub(super) const PATTERN: [u64; 6] = [
    0xaaaa_aaaa_aaaa_aaaa,
    0xcccc_cccc_cccc_cccc,
    0xf0f0_f0f0_f0f0_f0f0,
    0xff00_ff00_ff00_ff00,
    0xffff_0000_ffff_0000,
    0xffff_ffff_0000_0000,
];

// Expression zero denotes false. Slots 1 through 32 denote the word,
// least significant bit first. All other slots denote binary AND gates.
struct Circuit {
    gates: Vec<[Lit; 2]>,
    live: Lit,
    value: Vec<Lit>,
    queue: Vec<usize>,
}

impl Circuit {
    fn and(&mut self, a: Lit, b: Lit) -> Lit {
        if a == Lit::FALSE || b == Lit::FALSE || a == !b {
            return Lit::FALSE;
        }
        if a == Lit::TRUE || a == b {
            return b;
        }
        if b == Lit::TRUE {
            return a;
        }
        let y = Var::new(self.gates.len()).lit();
        self.gates.push([a, b]);
        y
    }
    fn get(&self, l: Lit) -> Option<Lit> {
        let f = self.value[idx(l)];
        (!f.is_none()).then(|| f.not_if(!l.polarity()))
    }
    fn bind(&mut self, l: Lit, f: Lit) {
        if let Some(old) = self.get(l) {
            let a = self.and(old, !f);
            let b = self.and(!old, f);
            self.live = self.and(self.live, !a);
            self.live = self.and(self.live, !b);
        } else {
            self.value[idx(l)] = f.not_if(!l.polarity());
            self.queue.push(idx(l));
        }
    }
    // Each eligible clause has just one unknown literal. If every
    // valuation of the known expressions forces at least one polarity,
    // the positive forcing terms define the output on every model.
    fn determine(&mut self, y: usize, defs: &[usize], cnf: &[LitVec]) -> Option<Lit> {
        let mut args = Vec::new();
        let mut cover = 0;
        for &i in defs {
            let mut mask = u64::MAX;
            for &l in cnf[i].iter().filter(|&&l| idx(l) != y) {
                let f = self.get(l)?;
                if f == Lit::FALSE {
                    continue;
                }
                if f == Lit::TRUE {
                    mask = 0;
                    break;
                }
                let j = args.iter().position(|&a| a == idx(f)).unwrap_or_else(|| {
                    args.push(idx(f));
                    args.len() - 1
                });
                let bits = *PATTERN.get(j)?;
                mask &= if f.polarity() { !bits } else { bits };
            }
            cover |= mask;
        }
        if cover != u64::MAX {
            return None;
        }
        let mut forced = [Lit::FALSE; 2];
        for &i in defs {
            let mut term = Lit::TRUE;
            let mut side = 0;
            for &l in cnf[i].iter() {
                if idx(l) == y {
                    side = usize::from(!l.polarity());
                } else {
                    term = self.and(term, !self.get(l)?);
                }
            }
            forced[side] = !self.and(!forced[side], !term);
        }
        Some(if idx(forced[0]) <= idx(forced[1]) {
            forced[0]
        } else {
            !forced[1]
        })
    }
    fn build(
        n: usize,
        cnf: &[LitVec],
        base: &[Lit],
        word: &[Lit],
    ) -> Option<(Self, Vec<(Lit, Lit)>)> {
        let mut dag = Self {
            gates: vec![[Lit::FALSE; 2]; 33],
            live: Lit::TRUE,
            value: vec![Lit::NONE; n + 1],
            queue: vec![],
        };
        let mut adj = vec![vec![]; n + 1];
        for (i, c) in cnf.iter().enumerate() {
            for &l in c.iter() {
                adj[idx(l)].push(i);
            }
            if let [l] = c.as_slice() {
                dag.bind(*l, Lit::TRUE);
            }
        }
        dag.bind(Lit::TRUE, Lit::TRUE);
        for &l in base {
            dag.bind(l, Lit::TRUE);
        }
        let mut defs = vec![vec![]; n + 1];
        let mut used = vec![false; cnf.len()];
        let mut head = 0;
        for stage in 0..2 {
            if stage == 1 {
                for (i, &l) in word.iter().rev().enumerate() {
                    dag.bind(l, Var::new(i + 1).lit());
                }
            }
            while head < dag.queue.len() {
                let x = dag.queue[head];
                head += 1;
                'next: for &i in &adj[x] {
                    if used[i] {
                        continue;
                    }
                    let mut unknown = None;
                    for &l in cnf[i].iter() {
                        match dag.get(l) {
                            Some(Lit::TRUE) => continue 'next,
                            Some(_) => (),
                            None if unknown.is_some() => continue 'next,
                            None => unknown = Some(idx(l)),
                        }
                    }
                    let Some(y) = unknown else {
                        continue;
                    };
                    if defs[y].contains(&i) {
                        continue;
                    }
                    defs[y].push(i);
                    if let Some(f) = dag.determine(y, &defs[y], cnf) {
                        dag.bind(Var::new(y).lit(), f);
                        // We may drop these clauses. Even if both polarities
                        // were forced on some input, no model was lost.
                        for &d in &defs[y] {
                            used[d] = true;
                        }
                    }
                }
            }
        }
        let mut watch = vec![];
        let mut seen = vec![false; n + 1];
        for (i, c) in cnf.iter().enumerate() {
            if used[i] || c.iter().any(|&l| dag.get(l) == Some(Lit::TRUE)) {
                continue;
            }
            if c.iter().any(|&l| dag.get(l).is_none()) {
                for &l in c.iter() {
                    if let Some(f) = dag.get(l)
                        && !f.var().is_constant()
                        && !seen[idx(l)]
                    {
                        watch.push((l, f));
                        seen[idx(l)] = true;
                    }
                }
            } else {
                let mut fail = Lit::TRUE;
                for &l in c.iter() {
                    fail = dag.and(fail, !dag.get(l)?);
                }
                dag.live = dag.and(dag.live, !fail);
            }
        }
        Some((dag, watch))
    }
}
const WIDTH: usize = 8;
const BLOCK: i32 = 64 * WIDTH as i32;
const LOW_BITS: usize = BLOCK.trailing_zeros() as usize;

pub(super) enum Outcome {
    Conflict,
    Units(Vec<Lit>),
}

pub(super) fn project(
    n: usize,
    cnf: &[LitVec],
    base: &[Lit],
    word: &[Lit],
    bound: i32,
    stop: &impl Fn() -> bool,
) -> Option<Outcome> {
    if word.len() != 32 || !(1..=1_000_000).contains(&bound) {
        return None;
    }
    let (dag, watch) = Circuit::build(n, cnf, base, word)?;
    // All lanes in an aligned block share their high bits, including
    // the sign. A bit fixed before binding the word must agree with every
    // surviving lane. Low bits still need the per-lane circuit check.
    let mut fixed = 0i32;
    let mut bits = 0i32;
    for (j, &l) in word.iter().rev().enumerate().skip(LOW_BITS) {
        if let Some(b) = dag.get(l).and_then(|v| v.try_constant()) {
            fixed |= 1 << j;
            bits |= i32::from(b) << j;
        }
    }
    // Mark the last use of every live signal. The filter and the watched
    // expressions are still needed after all gates have been evaluated.
    let mut last = vec![0; dag.gates.len()];
    last[idx(dag.live)] = usize::MAX;
    for &(_, f) in &watch {
        last[idx(f)] = usize::MAX;
    }
    for i in (33..dag.gates.len()).rev() {
        if last[i] != 0 {
            for l in dag.gates[i] {
                last[idx(l)] = last[idx(l)].max(i);
            }
        }
    }
    // Reserve constants and input patterns across blocks. Other slots
    // hold a gate and its complement only until the final reader.
    let mut slots = vec![0; last.len()];
    for (i, slot) in slots[..33].iter_mut().enumerate() {
        *slot = 2 * i;
    }
    let mut count = 66;
    let mut free = vec![];
    let mut plan = vec![];
    for i in 33..last.len() {
        if last[i] == 0 {
            continue;
        }
        let args = dag.gates[i].map(|l| {
            let j = idx(l);
            let slot = slots[j];
            if j >= 33 && last[j] == i {
                free.push(slot);
                last[j] = 0; // Return the slot once even for a repeated input.
            }
            slot + usize::from(!l.polarity())
        });
        let out = free.pop().unwrap_or_else(|| {
            count += 2;
            count - 2
        });
        slots[i] = out;
        plan.push((args, out));
    }
    if plan.len() > 38000 {
        return None;
    }
    let at = |l: Lit| slots[idx(l)] + usize::from(!l.polarity());
    let live = at(dag.live);
    let mut values = vec![[0u64; WIDTH]; count];
    values[1] = [u64::MAX; WIDTH];
    for j in 0..LOW_BITS {
        let p = std::array::from_fn(|k| {
            if j < 6 {
                PATTERN[j]
            } else if k >> (j - 6) & 1 == 1 {
                u64::MAX
            } else {
                0
            }
        });
        values[2 * j + 2] = p;
        values[2 * j + 3] = p.map(|a| !a);
    }
    let mut left: Vec<_> = watch.iter().map(|&(l, f)| (l, at(f), 0u8)).collect();
    let mut any = false;
    for x in ((-bound).div_euclid(BLOCK) * BLOCK..bound).step_by(BLOCK as usize) {
        if stop() {
            return None;
        }
        if x & fixed != bits {
            continue;
        }
        for j in LOW_BITS..32 {
            let s = ((x >> j) & 1) as usize;
            values[2 * j + 2] = values[s];
            values[2 * j + 3] = values[s ^ 1];
        }
        for &([a, b], out) in &plan {
            // Either input may share its slot with the output.
            let a = values[a];
            let b = values[b];
            let f = std::array::from_fn(|k| a[k] & b[k]);
            values[out] = f;
            values[out + 1] = f.map(|a| !a);
        }
        let mut mask = values[live];
        for (j, m) in mask.iter_mut().enumerate() {
            let y = x + j as i32 * 64;
            let lo = (-bound - y).clamp(0, 64);
            let hi = (bound - y).clamp(0, 64);
            *m &= ((1u128 << hi) - (1u128 << lo)) as u64;
        }
        if mask == [0; WIDTH] {
            continue;
        }
        any = true;
        left.retain_mut(|&mut (_, i, ref mut seen)| {
            for (&m, &v) in mask.iter().zip(&values[i]) {
                if m & v != 0 {
                    *seen |= 1;
                }
                if m & !v != 0 {
                    *seen |= 2;
                }
            }
            *seen != 3
        });
        if left.is_empty() {
            return Some(Outcome::Units(vec![]));
        }
    }
    Some(if any {
        Outcome::Units(left.into_iter().map(|(l, _, s)| l.not_if(s == 2)).collect())
    } else {
        Outcome::Conflict
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn bit(i: usize) -> Lit {
        Var::new(i).lit()
    }

    #[test]
    fn signed_endpoints_and_partial_blocks() {
        let word: Vec<_> = (1..=32).map(bit).collect();
        for b in [1i32, 63, 64, 65, 511, 512, 513, 1000] {
            for x in [-b - 1, -b, -1, 0, b - 1, b] {
                let fixed: Vec<_> = word
                    .iter()
                    .enumerate()
                    .map(|(i, &l)| l.not_if((x >> (31 - i)) & 1 == 0))
                    .collect();
                let result = project(32, &[], &fixed, &word, b, &|| false).unwrap();
                assert_eq!(
                    matches!(result, Outcome::Conflict),
                    !(-b..b).contains(&x),
                    "{x} in [-{b},{b})"
                );
            }
        }
        assert!(project(32, &[], &[], &word, 100, &|| true).is_none());
    }

    #[test]
    fn fixed_high_bits_respect_inverted_sign_and_partial_lanes() {
        let mut word: Vec<_> = (1..=32).map(bit).collect();
        word[0] = !word[0];
        // A unit fixes the physical sign wire, while an assumption
        // selects alternating blocks. The last bit varies within each.
        for negative in [false, true] {
            let cnf = [LitVec::from([bit(1).not_if(negative)])];
            for odd_block in [false, true] {
                for odd in [false, true] {
                    let base = [
                        word[31 - LOW_BITS].not_if(!odd_block),
                        word[31].not_if(!odd),
                    ];
                    for bound in [BLOCK - 1, BLOCK, BLOCK + 1, BLOCK + 2] {
                        let exists = (-bound..bound).any(|x| {
                            (x < 0) == negative
                                && (x & BLOCK != 0) == odd_block
                                && (x & 1 != 0) == odd
                        });
                        let result = project(32, &cnf, &base, &word, bound, &|| false).unwrap();
                        assert_eq!(matches!(result, Outcome::Units(_)), exists);
                    }
                }
            }
        }
    }

    #[test]
    fn a_fixed_interface_bit_may_be_used_but_a_free_bit_may_not() {
        let word: Vec<_> = (1..=32).map(bit).collect();
        // For -2 <= x < 2 the two most significant bits agree. Derive
        // equality and expose it through an otherwise unconstrained clause.
        let (a, b, y, z, t) = (bit(1), bit(2), bit(33), bit(34), bit(35));
        let clauses: Vec<LitVec> = [[a, b, y], [!a, !b, y], [a, !b, !y], [!a, b, !y], [!y, z, t]]
            .into_iter()
            .map(|c| c.into_iter().collect())
            .collect();
        let Outcome::Units(bits) = project(35, &clauses, &[], &word, 2, &|| false).unwrap() else {
            panic!()
        };
        assert_eq!(bits, vec![y]);
    }

    #[test]
    fn watched_values_and_late_readers_survive_slot_reuse() {
        let word: Vec<_> = (1..=32).map(bit).collect();
        let mut clauses = vec![];
        let mut gate = 32;
        let mut and = |a: Lit, b: Lit| {
            gate += 1;
            let y = bit(gate);
            clauses.extend([LitVec::from([!a, !b, y]), [a, !y].into(), [b, !y].into()]);
            y
        };
        // The top bits agree throughout the interval. Keep the first
        // mismatch for observation, and use the second again after a
        // long chain of temporary expressions over the changing low bits.
        let early = and(word[0], !word[1]);
        let shared = and(!word[0], word[1]);
        let mut tmp = and(!shared, word[31]);
        for &l in &word[20..31] {
            tmp = and(!tmp, l);
        }
        let late = and(shared, !tmp);
        let free = [bit(gate + 1), bit(gate + 2)];
        for l in [early, tmp, late] {
            clauses.push([l, free[0], free[1]].into());
        }
        let Outcome::Units(bits) =
            project(gate + 2, &clauses, &[], &word, BLOCK * 2 + 1, &|| false).unwrap()
        else {
            panic!()
        };
        assert_eq!(bits, vec![!early, !late]);
    }

    #[test]
    fn every_concrete_model_survives_projection() {
        // Four sign-extended bits and three free Boolean variables.
        // Repeated pins, partial definitions and contradictory assumptions
        // all occur in these small instances.
        let mut random = 109u32;
        let mut next = || {
            random = random.wrapping_mul(1664525).wrapping_add(1013904223);
            bit(1 + ((random >> 16) % 7) as usize).not_if(random >> 31 != 0)
        };
        let mut word = vec![bit(4); 29];
        word.extend([bit(3), bit(2), bit(1)]);
        let (mut conflicts, mut surviving, mut units) = (0, 0, 0);
        for i in 0..384 {
            let bound = 1 + i % 8;
            let cnf: Vec<LitVec> = (0..12)
                .map(|j| (0..(2 + (i + j) % 2)).map(|_| next()).collect())
                .collect();
            let base: Vec<_> = (0..i % 3).map(|_| next()).collect();
            let result = project(7, &cnf, &base, &word, bound, &|| false).unwrap();
            if matches!(result, Outcome::Conflict) {
                conflicts += 1;
            }
            for state in 0..128 {
                let val = |l: Lit| ((state >> (idx(l) - 1)) & 1 == 1) == l.polarity();
                let x = (state & 7) - (state & 8);
                if !(-bound..bound).contains(&x)
                    || !base.iter().copied().all(val)
                    || !cnf.iter().all(|c| c.iter().copied().any(val))
                {
                    continue;
                }
                surviving += 1;
                let Outcome::Units(bits) = &result else {
                    panic!("false conflict on {state} in trial {i}")
                };
                units += bits.len();
                assert!(bits.iter().copied().all(val));
            }
        }
        assert!(conflicts > 0 && surviving > 0 && units > 0);
    }
}
