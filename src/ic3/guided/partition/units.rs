//! Reuse the occurrence lists of the residual clauses across guard cases.
//! The outer solver eliminates variables, so keep these clauses from
//! before elimination. Each case starts from scratch on compact indices.
use super::{Lit, idx, set, value};
use std::ops::Range;

// Visiting an occurrence means that this literal just became false.
// Store the remaining alternatives inline for short clauses. Preserve
// clause order so the same implication wins when several force a value.
#[derive(Clone, Copy)]
enum Occurrence {
    Binary(Lit, bool),
    Ternary {
        a: Lit,
        b: Lit,
        root_a: bool,
        root_b: bool,
    },
    Clause(usize),
}

// Contains only consequences of the guard choices and permanent clauses.
// The variable order is fixed, but appending gates moves the second frame.
pub(super) struct Snapshot {
    values: Vec<i8>,
    roots: Vec<usize>,
    stride: usize,
}

impl Snapshot {
    // A fresh snapshot's roots already have the current frame stride.
    pub(super) fn roots(&self) -> &[usize] {
        &self.roots
    }

    pub(super) fn bytes(&self) -> usize {
        self.values.capacity() + self.roots.capacity() * size_of::<usize>()
    }
}

pub(super) struct Units {
    empty_clause: bool,
    original: Vec<usize>,
    clauses: Vec<Range<usize>>,
    literals: Vec<(Lit, bool)>,
    offsets: Vec<usize>,
    occurrences: Vec<Occurrence>,
    units: Vec<Lit>,
    values: Vec<i8>,
    pending: Vec<(Lit, bool)>,
}

fn key(l: Lit) -> usize {
    u32::from(l) as usize
}

impl Units {
    pub(super) fn new(cnf: &[Vec<Lit>], original: Vec<usize>, outputs: Vec<usize>) -> Self {
        let mut offsets = vec![0; 2 * original.len() + 1];
        let mut units = vec![];
        for c in cnf {
            if let [l] = c[..] {
                units.push(l);
            }
            for &l in c {
                offsets[key(l) + 1] += 1;
            }
        }
        for i in 1..offsets.len() {
            offsets[i] += offsets[i - 1];
        }
        let mut next = offsets.clone();
        let mut occurrences = vec![Occurrence::Clause(0); *offsets.last().unwrap()];
        let mut literals = vec![];
        let mut clauses = vec![];
        for (id, c) in cnf.iter().enumerate() {
            // A cached refutation has no output. Its consequences, like
            // backward implications, must be recorded as new roots.
            let root = |a: Lit| outputs.get(id) != Some(&original[idx(a)]);
            let mut add = |l: Lit, occ| {
                let p = &mut next[key(l)];
                occurrences[*p] = occ;
                *p += 1;
            };
            match c.as_slice() {
                &[a, b] => {
                    add(a, Occurrence::Binary(b, root(b)));
                    add(b, Occurrence::Binary(a, root(a)));
                }
                &[x, y, z] => {
                    for (l, a, b) in [(x, y, z), (y, x, z), (z, x, y)] {
                        add(
                            l,
                            Occurrence::Ternary {
                                a,
                                b,
                                root_a: root(a),
                                root_b: root(b),
                            },
                        );
                    }
                }
                _ => {
                    let start = literals.len();
                    for &l in c {
                        literals.push((l, root(l)));
                        add(l, Occurrence::Clause(clauses.len()));
                    }
                    clauses.push(start..literals.len());
                }
            }
        }
        let values = vec![0; original.len()];
        Self {
            empty_clause: cnf.iter().any(|c| c.is_empty()),
            original,
            clauses,
            literals,
            offsets,
            occurrences,
            units,
            values,
            pending: vec![],
        }
    }

    // The blocking clause contains the negations of the guard choices.
    // Revisit only clauses in which an assigned literal became false.
    pub(super) fn apply(
        &mut self,
        block: &[Lit],
        vals: &mut [i8],
        roots: &mut Vec<usize>,
    ) -> Option<()> {
        self.values.fill(0);
        self.pending.clear();
        self.pending.extend(self.units.iter().map(|&l| (l, true)));
        self.extend(block, vals, roots)
    }

    pub(super) fn advance(&mut self, old: usize, new: usize) {
        for i in &mut self.original {
            if *i >= old {
                *i += new - old;
            }
        }
    }

    // Both snapshot restoration and propagation write through original.
    // The rest of the window stays fixed across all cases of one target.
    // Merge adjacent blocks so dense regions still use a single copy.
    pub(super) fn writable_ranges(&self, len: usize) -> Vec<Range<usize>> {
        const BLOCK: usize = 64;
        let mut marked = vec![false; len.div_ceil(BLOCK)];
        for &i in &self.original {
            marked[i / BLOCK] = true;
        }
        let mut ranges = vec![];
        let mut i = 0;
        while i < marked.len() {
            if !marked[i] {
                i += 1;
                continue;
            }
            let start = i * BLOCK;
            while i < marked.len() && marked[i] {
                i += 1;
            }
            ranges.push(start..len.min(i * BLOCK));
        }
        ranges
    }

    // Pause after propagating the shared suffix, before permanent units.
    pub(super) fn partial(&mut self, suffix: &[Lit], vals: &mut [i8]) -> Option<Snapshot> {
        self.values.fill(0);
        self.pending.clear();
        let mut roots = vec![];
        self.extend(suffix, vals, &mut roots)?;
        Some(self.save(vals, roots))
    }

    pub(super) fn snapshot(
        &mut self,
        partial: Option<&Snapshot>,
        choices: &[Lit],
        vals: &mut [i8],
    ) -> Option<Snapshot> {
        let mut roots = vec![];
        if let Some(partial) = partial {
            self.restore(partial, vals, &mut roots)?;
            self.pending.extend(self.units.iter().map(|&l| (l, true)));
            self.extend(choices, vals, &mut roots)?;
        } else {
            self.apply(choices, vals, &mut roots)?;
        }
        Some(self.save(vals, roots))
    }

    fn save(&self, vals: &[i8], roots: Vec<usize>) -> Snapshot {
        Snapshot {
            values: self.values.clone(),
            roots,
            stride: vals.len() / 2,
        }
    }

    pub(super) fn restore(
        &mut self,
        state: &Snapshot,
        vals: &mut [i8],
        roots: &mut Vec<usize>,
    ) -> Option<()> {
        let stride = vals.len() / 2;
        self.values.copy_from_slice(&state.values);
        for (&i, &sign) in self.original.iter().zip(&self.values) {
            if sign != 0 {
                if vals[i] == -sign {
                    return None;
                }
                vals[i] = sign;
            }
        }
        roots.extend(state.roots.iter().map(|&i| {
            if i < state.stride {
                i
            } else {
                i - state.stride + stride
            }
        }));
        self.pending.clear();
        Some(())
    }

    pub(super) fn extend(
        &mut self,
        block: &[Lit],
        vals: &mut [i8],
        roots: &mut Vec<usize>,
    ) -> Option<()> {
        if self.empty_clause {
            return None;
        }
        self.pending.extend(block.iter().map(|&l| (!l, true)));
        while let Some((l, root)) = self.pending.pop() {
            match value(&self.values, l) {
                1 => continue,
                -1 => return None,
                _ => (),
            }
            set(&mut self.values, l);
            let j = self.original[idx(l)];
            let sign = if l.polarity() { 1 } else { -1 };
            if vals[j] == -sign {
                return None;
            }
            vals[j] = sign;
            if root {
                roots.push(j);
            }
            let k = key(!l);
            'clause: for &occ in &self.occurrences[self.offsets[k]..self.offsets[k + 1]] {
                let id = match occ {
                    Occurrence::Binary(a, root) => {
                        match value(&self.values, a) {
                            -1 => return None,
                            0 => self.pending.push((a, root)),
                            _ => (),
                        }
                        continue;
                    }
                    Occurrence::Ternary {
                        a,
                        b,
                        root_a,
                        root_b,
                    } => {
                        match (value(&self.values, a), value(&self.values, b)) {
                            (-1, -1) => return None,
                            (0, -1) => self.pending.push((a, root_a)),
                            (-1, 0) => self.pending.push((b, root_b)),
                            _ => (),
                        }
                        continue;
                    }
                    Occurrence::Clause(id) => id,
                };
                let mut free = None;
                for &(a, root) in &self.literals[self.clauses[id].clone()] {
                    match value(&self.values, a) {
                        1 => continue 'clause,
                        0 if free.replace((a, root)).is_some() => continue 'clause,
                        _ => (),
                    }
                }
                self.pending.push(free?);
            }
        }
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Var, propagate};
    use super::*;

    #[test]
    fn writable_ranges_cover_both_frames_after_targets_are_appended() {
        let [x, y, z] = [1, 2, 3].map(|i| Var::new(i).lit());
        let mut index = Units::new(&[vec![!x, y]], vec![0, 63, 64, 385], vec![]);
        assert_eq!(index.writable_ranges(386), [0..128, 384..386]);
        let snapshot = index.snapshot(None, &[!x], &mut [0; 386]).unwrap();
        index.advance(193, 257);
        let ranges = index.writable_ranges(514);
        assert_eq!(ranges, [0..128, 448..512]);

        let mut fixed = [0; 514];
        fixed[63] = 1;
        fixed[200] = -1;
        fixed[513] = 1;
        let mut vals = fixed;
        for bit in [z, !z] {
            let mut roots = vec![];
            index.restore(&snapshot, &mut vals, &mut roots).unwrap();
            index.extend(&[!bit], &mut vals, &mut roots).unwrap();
            assert_eq!(vals[64], 1);
            assert_eq!(vals[449], if bit == z { 1 } else { -1 });
            for r in &ranges {
                vals[r.clone()].copy_from_slice(&fixed[r.clone()]);
            }
            assert_eq!(vals, fixed);
        }
    }

    #[test]
    fn restoring_a_guard_rebases_roots_and_forgets_target_seeds() {
        let [x, y, z] = [1, 2, 3].map(|i| Var::new(i).lit());
        // y is in frame one. The first implication has no defining output.
        let mut index = Units::new(&[vec![!x, y]], vec![0, 2, 5, 3], vec![]);
        let snapshot = index.snapshot(None, &[!x], &mut [0; 8]).unwrap();
        index.advance(4, 7);
        for bit in [z, !z] {
            let mut vals = [0; 14];
            let mut roots = vec![];
            index.restore(&snapshot, &mut vals, &mut roots).unwrap();
            assert_eq!(roots, [2, 8]);
            assert_eq!((vals[2], vals[5], vals[8]), (1, 0, 1));
            index.extend(&[!bit], &mut vals, &mut roots).unwrap();
            assert_eq!(vals[3], if bit == z { 1 } else { -1 });
        }
        let mut conflict = [0; 14];
        conflict[8] = -1;
        assert!(
            index
                .restore(&snapshot, &mut conflict, &mut vec![])
                .is_none()
        );
    }

    #[test]
    fn roots_keep_backward_implications_and_cache_consequences() {
        let [x, y, z, out] = [1, 2, 3, 4].map(|i| Var::new(i).lit());
        // The first clause lost its fixed output (gate 7), so !y is
        // a backward implication despite occupying the last position.
        // The last clause comes from the cache and has no output.
        let cnf = vec![vec![!x, !y], vec![!z, out], vec![y, z]];
        let mut index = Units::new(&cnf, vec![0, 6, 3, 5, 2], vec![7, 2]);
        let mut values = [0; 8];
        let mut roots = vec![];
        index.apply(&[!x], &mut values, &mut roots).unwrap();
        assert_eq!(roots, [6, 3, 5]);
        assert_eq!(values[2], 1);

        let mut roots = vec![];
        index.apply(&[out], &mut [0; 8], &mut roots).unwrap();
        assert_eq!(roots, [2, 5, 3, 6]);
    }

    #[test]
    fn inline_and_scanned_clauses_distinguish_forward_and_backward_roots() {
        let clause = [
            Var::new(1).lit(),
            !Var::new(2).lit(),
            Var::new(3).lit(),
            !Var::new(4).lit(),
        ];
        let original = vec![0, 5, 4, 7, 1];
        for n in 2..=clause.len() {
            for outputs in [vec![], vec![original[n]]] {
                let mut units =
                    Units::new(&[clause[..n].to_vec()], original.clone(), outputs.clone());
                for i in 0..n {
                    let mut block = clause[..n].to_vec();
                    let implied = block.remove(i);
                    let mut vals = [0; 8];
                    let mut roots = vec![];
                    units.apply(&block, &mut vals, &mut roots).unwrap();
                    let j = original[idx(implied)];
                    assert_eq!(vals[j], if implied.polarity() { 1 } else { -1 });
                    assert_eq!(roots.contains(&j), !outputs.contains(&j));
                }
                assert!(
                    units
                        .apply(&clause[..n], &mut [0; 8], &mut vec![])
                        .is_none()
                );
            }
        }
    }

    #[test]
    fn initial_propagation_keeps_decisions_and_reverse_implications() {
        let [x, y, z] = [1, 2, 3].map(|i| Var::new(i).lit());
        let cnf = vec![vec![x], vec![!x, y], vec![!z, !y]];
        let mut values = [0; 4];
        assert_eq!(propagate(&cnf, &mut values), Some(vec![1, 3]));
        assert_eq!(values, [0, 1, 1, -1]);
    }

    #[test]
    fn repeated_cases_agree_with_full_scans() {
        let mut seed = 7829u32;
        let mut draw = || {
            seed ^= seed << 13;
            seed ^= seed >> 17;
            seed ^= seed << 5;
            seed as usize
        };
        // SAT indices and circuit indices need not have the same order.
        let map = vec![0, 8, 4, 11, 7, 1, 3];
        let translate = |l: Lit| Var::new(map[idx(l)]).lit().not_if(!l.polarity());
        for trial in 0..512 {
            let mut cnf = vec![];
            for _ in 0..1 + draw() % 18 {
                let mut c = vec![];
                for _ in 0..1 + draw() % 4 {
                    let v = Var::new(1 + draw() % 6);
                    c.push(v.lit().not_if(draw() % 2 == 0));
                }
                cnf.push(c);
            }
            if trial % 31 == 0 {
                cnf.push(vec![]);
            }
            let original: Vec<Vec<_>> = cnf
                .iter()
                .map(|c| c.iter().copied().map(translate).collect())
                .collect();
            let mut index = Units::new(&cnf, map.clone(), vec![]);
            for bits in 0u32..8 {
                let block: Vec<_> = (1..=3)
                    .map(|i| Var::new(i).lit().not_if(bits & (1 << i - 1) != 0))
                    .collect();
                let mut values = [0; 12];
                values[2] = -1;
                for &a in &block {
                    set(&mut values, translate(!a));
                }
                let mut expected = values;
                let mut roots = vec![];
                let result = index.apply(&block, &mut values, &mut roots);
                assert_eq!(result, propagate(&original, &mut expected).map(|_| ()));
                if result.is_some() {
                    assert_eq!(values, expected);
                }
                for split in 0..=block.len() {
                    let mut resumed = [0; 12];
                    resumed[2] = -1;
                    let snapshot =
                        index
                            .partial(&block[split..], &mut [0; 12])
                            .and_then(|partial| {
                                index.snapshot(Some(&partial), &block[..split], &mut resumed)
                            });
                    assert_eq!(snapshot.is_some(), result.is_some());
                    if let Some(entry) = snapshot {
                        assert_eq!(resumed, values);
                        assert_eq!(entry.roots, roots);
                    }
                }
            }
        }
    }
}
