//! Share the definitions of overlapping arithmetic circuits. Each search
//! has its own pool and a single namespace for folded signals. The choice
//! of solver only affects cost. Every query supplies all its own roots.
use super::{CaDiCaL, Case, CaseMap, Lit, Satif, Var, Window, cofactor::Cofactors};

struct Entry {
    solver: CaDiCaL,
    // Stable signal number for SAT variables 1, 2, ... in allocation order.
    signals: Vec<usize>,
}

#[derive(Default)]
pub(super) struct Pool {
    entries: Vec<Entry>,
    owners: Vec<u128>,
    seen: Vec<bool>,
    map: CaseMap,
    stored: usize,
}

impl Pool {
    // Count shared gates once even when several outputs depend on them.
    // The frontier contains original frame-zero word signals only.
    fn support(&mut self, w: &Window, queue: &[usize]) -> Option<Vec<usize>> {
        self.seen.resize(w.stride, false);
        let mut stack = queue.to_vec();
        let mut word = vec![];
        while let Some(i) = stack.pop() {
            if self.seen[i] {
                continue;
            }
            self.seen[i] = true;
            word.push(i);
            if word.len() > 20_000 {
                break;
            }
            stack.extend(w.ts.rel.dep(Var::new(i)).iter().map(|&v| usize::from(v)));
        }
        for &i in &word {
            self.seen[i] = false;
        }
        (1_000..=20_000).contains(&word.len()).then_some(word)
    }

    fn select(&mut self, word: &[usize], extra: usize) -> Option<usize> {
        self.owners.resize(self.seen.len(), 0);
        let mut scores = [0usize; u128::BITS as usize];
        for &i in word {
            let mut mask = self.owners[i];
            while mask != 0 {
                scores[mask.trailing_zeros() as usize] += 1;
                mask &= mask - 1;
            }
        }
        // Avoid growing a large unrelated formula for a small overlap.
        let mut best = 0;
        let mut id = self.entries.len();
        for (j, entry) in self.entries.iter().enumerate() {
            let n = scores[j];
            let size = entry.signals.len();
            if n > best && 4 * n >= size.max(word.len()) && size + word.len() - n + extra <= 25_000
            {
                best = n;
                id = j;
            }
        }
        if id == self.entries.len() {
            if id == scores.len() || word.len() + extra > 25_000 {
                return None;
            }
            let mut solver = CaDiCaL::focused();
            solver.new_var();
            solver.add_clause(&[Lit::TRUE]);
            self.entries.push(Entry {
                solver,
                signals: vec![],
            });
        }
        Some(id)
    }

    pub(super) fn query(
        &mut self,
        w: &Window,
        c: &mut Cofactors,
        roots: &[Lit],
        queue: &[usize],
        extra: usize,
    ) -> Option<Case> {
        if self.stored >= 500_000 {
            return None;
        }
        let word = self.support(w, queue)?;
        let id = self.select(&word, extra)?;
        let Entry { solver, signals } = &mut self.entries[id];

        // Restore this solver's numbering. Only newly encountered symbols
        // reach the expansion stack. The original per-case map is untouched
        // so it remains usable after an inconclusive probe.
        let map = &mut self.map;
        map.reset(c.size());
        for (j, &i) in signals.iter().enumerate() {
            map.bind(i, Var::new(j + 1));
        }
        let mut stack = vec![];
        let boundary: Vec<_> = roots
            .iter()
            .map(|&l| map.symbol(l, solver, &mut stack))
            .collect();
        let mut clause = vec![];
        while let Some(i) = stack.pop() {
            c.expand(i, w, map, solver, &mut stack, &mut clause);
        }
        self.stored += map.touched.len() - signals.len();
        signals.extend_from_slice(&map.touched[signals.len()..]);
        for i in word {
            self.owners[i] |= 1 << id;
        }

        // Prior gates are permanent consequences of the same transition
        // relation. Assignments that justified folding are never asserted.
        if solver.solve_limited(&boundary, 3000)? {
            Some(Case::Possible(vec![]))
        } else {
            c.record(solver, roots, &boundary);
            Some(Case::Excluded)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Transys, TransysIf, idx};
    use super::*;

    #[test]
    fn alternating_disjoint_words_preserves_numbering_and_temporary_roots() {
        let mut ts = Transys::new();
        let words = [(); 2].map(|_| {
            let x = ts.new_var().lit();
            let y = ts.new_var().lit();
            let even = (0..1024).fold(x, |bit, _| ts.rel.new_xor(bit, y));
            let odd = ts.rel.new_xor(even, y);
            (x, y, even, odd)
        });
        let mut c = Cofactors::new(ts.rel.num_var());
        let mut pool = Pool::default();
        for mask in 0..16 {
            // Appending gates changes the frame stride but not the symbols
            // used by the arithmetic definitions.
            ts.new_var();
            let w = Window::new(&ts);
            for (x, y, even, odd) in words {
                let mut roots = [x, y, even, odd];
                for (j, l) in roots.iter_mut().enumerate() {
                    *l = l.not_if(mask & (1 << j) == 0);
                }
                let frontier = [idx(even), idx(odd)];
                let result = pool.query(&w, &mut c, &roots, &frontier, 4).unwrap();
                let expected =
                    (mask & 1 == (mask >> 2) & 1) && ((mask ^ (mask >> 1)) & 1 == (mask >> 3) & 1);
                assert_eq!(matches!(result, Case::Possible(_)), expected);
            }
        }
        assert_eq!(pool.entries.len(), 2);
    }

    #[test]
    fn skipped_word_does_not_pollute_the_next_lookup() {
        let mut ts = Transys::new();
        let x = ts.new_var().lit();
        let y = ts.new_var().lit();
        let mut bit = x;
        let mut middle = x;
        for i in 1..=20000 {
            bit = ts.rel.new_xor(bit, y);
            if i == 1024 {
                middle = bit;
            }
        }
        let w = Window::new(&ts);
        let mut pool = Pool::default();
        assert!(pool.support(&w, &[idx(x)]).is_none());
        assert!(pool.support(&w, &[idx(bit)]).is_none());
        let word = pool.support(&w, &[idx(middle), idx(middle)]).unwrap();
        assert_eq!(word.len(), 1026);
        assert!(pool.seen.iter().all(|&b| !b));
        assert!(pool.entries.is_empty());
    }
}
