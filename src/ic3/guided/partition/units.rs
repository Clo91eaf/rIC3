//! Reuse the occurrence lists of the residual clauses across guard cases.
//! The outer solver eliminates variables, so keep these clauses from
//! before elimination. Each case starts from scratch on compact indices.
use super::{Lit, idx, set, value};
use std::ops::Range;

pub(super) struct Units {
    empty_clause: bool,
    original: Vec<usize>,
    clauses: Vec<Range<usize>>,
    literals: Vec<Lit>,
    offsets: Vec<usize>,
    occurrences: Vec<usize>,
    units: Vec<Lit>,
    values: Vec<i8>,
    pending: Vec<Lit>,
}

fn key(l: Lit) -> usize {
    u32::from(l) as usize
}

impl Units {
    pub(super) fn new(cnf: &[Vec<Lit>], original: Vec<usize>) -> Self {
        let mut offsets = vec![0; 2 * original.len() + 1];
        let mut literals = vec![];
        let mut clauses = Vec::with_capacity(cnf.len());
        let mut units = vec![];
        for c in cnf {
            if let [l] = c[..] {
                units.push(l);
            }
            let start = literals.len();
            for &l in c {
                offsets[key(l) + 1] += 1;
            }
            literals.extend_from_slice(c);
            clauses.push(start..literals.len());
        }
        for i in 1..offsets.len() {
            offsets[i] += offsets[i - 1];
        }
        let mut next = offsets.clone();
        let mut occurrences = vec![0; literals.len()];
        for (id, c) in cnf.iter().enumerate() {
            for &l in c {
                let p = &mut next[key(l)];
                occurrences[*p] = id;
                *p += 1;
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
    pub(super) fn apply(&mut self, block: &[Lit], vals: &mut [i8]) -> Option<()> {
        if self.empty_clause {
            return None;
        }
        self.values.fill(0);
        self.pending.clear();
        self.pending.extend(self.units.iter().copied());
        self.pending.extend(block.iter().map(|&l| !l));
        while let Some(l) = self.pending.pop() {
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
            let k = key(!l);
            'clause: for &id in &self.occurrences[self.offsets[k]..self.offsets[k + 1]] {
                let mut free = None;
                for &a in &self.literals[self.clauses[id].clone()] {
                    match value(&self.values, a) {
                        1 => continue 'clause,
                        0 if free.replace(a).is_some() => continue 'clause,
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
            let mut index = Units::new(&cnf, map.clone());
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
                let result = index.apply(&block, &mut values);
                assert_eq!(result, propagate(&original, &mut expected));
                if result.is_some() {
                    assert_eq!(values, expected);
                }
            }
        }
    }
}
