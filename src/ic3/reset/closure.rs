//! Induction directly on the post-reset equalities and their exceptions.
//! Entry counterexamples split speculative equivalence classes. Each
//! exception must be absent on entry and remain absent in the active phase.
use super::{CaDiCaL, HashMap, Lit, Phase, Reset, Satif, Transys, TransysIf};
use std::collections::VecDeque;

impl Reset {
    fn failures(&self, ts: &Transys, phase: &Phase) -> VecDeque<Vec<Lit>> {
        let mut queries = VecDeque::new();
        for &(x, y) in &self.pairs {
            let (a, b) = (phase.map(ts.next(x)), phase.map(ts.next(y)));
            if a != b {
                queries.extend([vec![a, !b], vec![!a, b]]);
            }
        }
        queries
    }

    // Change only the candidates. On the last pass both directions of
    // every proposed equality must hold on all transitions from entry.
    fn refine(&mut self, ts: &Transys, entry: &mut Phase, stop: &impl Fn() -> bool) -> Option<()> {
        let regs: Vec<_> = ts.latch().map(|v| v.lit()).collect();
        let mut classes: HashMap<_, _> = self.pairs.iter().copied().collect();
        for _ in 0..16 {
            let mut changed = false;
            for query in self.failures(ts, entry) {
                if stop() {
                    return None;
                }
                if !entry.sat.solve_limited(&query, 2000)? {
                    continue;
                }
                changed = true;
                let mut first = HashMap::new();
                let mut next = HashMap::new();
                for &l in &regs {
                    let rep = classes.get(&l).copied().unwrap_or(l);
                    let value = entry.sat.sat_value(entry.map(ts.next(l))).unwrap_or(false);
                    let other = *first.entry((rep, value)).or_insert(l);
                    if other != l {
                        next.insert(l, other);
                    }
                }
                classes = next;
            }
            if !changed {
                return Some(());
            }
            if classes.len() >= self.pairs.len() {
                return None;
            }
            self.pairs = regs
                .iter()
                .filter_map(|&l| Some((l, *classes.get(&l)?)))
                .collect();
        }
        None
    }

    pub(super) fn close(&mut self, ts: &Transys, stop: impl Fn() -> bool) -> Option<Vec<Vec<Lit>>> {
        let mut start = CaDiCaL::new();
        ts.load_trans(&mut start, true);
        if start.solve_limited(&[!self.guard, !self.ready, ts.bad[0]], 2000)? {
            return None;
        }
        let mut entry = Phase::new(ts, self, false, CaDiCaL::new());
        entry.sweep(ts, None, &stop)?;
        if entry.sat.solve_limited(&[entry.map(ts.bad[0])], 12000)? {
            return None;
        }
        self.refine(ts, &mut entry, &stop)?;
        let mut active = Phase::new(ts, self, true, CaDiCaL::new());
        active.sweep(ts, None, &stop)?;
        if active.sat.solve_limited(&[active.map(ts.bad[0])], 12000)? {
            return None;
        }
        let mut pending = self.failures(ts, &active);
        let mut cubes = vec![];
        start.add_clause(&[!self.guard]);
        start.add_clause(&[self.ready]);
        while let Some(query) = pending.pop_front() {
            loop {
                if stop() {
                    return None;
                }
                if !active.sat.solve_limited(&query, 2000)? {
                    break;
                }
                if cubes.len() >= 512 {
                    return None;
                }
                let mut cube = active.lift(ts, &query, None)?;
                if !exclude_entry(ts, &mut start, &mut cube) || cube.is_empty() {
                    return None;
                }
                active
                    .sat
                    .add_clause(&cube.iter().map(|&x| !x).collect::<Vec<_>>());
                pending.push_back(cube.iter().map(|&l| active.map(ts.next(l))).collect());
                cubes.push(cube);
            }
        }
        Some(cubes)
    }
}

// Minimize against the entry image, without assuming any of the active
// equalities. Even if the resulting cube includes extra states, each one
// must still be excluded by induction before a proof is returned.
fn exclude_entry(ts: &Transys, entry: &mut CaDiCaL, cube: &mut Vec<Lit>) -> bool {
    let mut ass: Vec<_> = cube.iter().map(|&l| ts.next(l)).collect();
    if entry.solve_limited(&ass, 3000) != Some(false) {
        return false;
    }
    cube.retain(|&l| entry.unsat_has(ts.next(l)));
    let mut k = 0;
    while k < cube.len() {
        let l = cube.swap_remove(k);
        ass.clear();
        ass.extend(cube.iter().map(|&a| ts.next(a)));
        if entry.solve_limited(&ass, 50) != Some(false) {
            let n = cube.len();
            cube.push(l);
            cube.swap(k, n);
            k += 1;
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn split_bad_entry_pair_and_block_predecessor_of_exception() {
        let mut ts = Transys::new();
        let i = ts.new_var();
        ts.add_input(i);
        let ready = ts.new_var();
        let guard = ts.new_var();
        let x = ts.new_var();
        let y = ts.new_var();
        let z = ts.new_var();
        let w = ts.new_var();
        let zero = Some(Lit::FALSE);
        ts.add_latch(ready, zero, Lit::TRUE);
        ts.add_latch(guard, zero, ready.lit());
        ts.add_latch(x, zero, i.lit());
        let flip = ts.rel.new_and([guard.lit(), z.lit()]);
        let next = ts.rel.new_xor(i.lit(), flip);
        ts.add_latch(y, zero, next);
        let delayed = ts.rel.new_and([guard.lit(), w.lit()]);
        ts.add_latch(z, zero, delayed);
        ts.add_latch(w, zero, Lit::FALSE);
        let diff = ts.rel.new_xor(x.lit(), y.lit());
        ts.bad.push(ts.rel.new_and([guard.lit(), diff]));
        let mut reset = Reset {
            ready: ready.lit(),
            guard: guard.lit(),
            pairs: vec![(y.lit(), x.lit()), (z.lit(), x.lit())],
        };
        let cubes = reset.close(&ts, || false).unwrap();
        assert_eq!(reset.pairs, vec![(y.lit(), x.lit())]);
        assert_eq!(cubes, vec![vec![z.lit()], vec![w.lit()]]);
        assert!(reset.close(&ts, || true).is_none());
        // w can now become true. Excluding z alone would be unsound.
        ts.next.insert(w, i.lit());
        assert!(reset.close(&ts, || false).is_none());
    }
}
