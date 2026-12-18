//! Specialize a word under fixed leaf assumptions. Evaluate every remaining
//! assignment in parallel, then encode only the outputs requested in this
//! branch. The encoding is conditional so a SAT core remains reusable even
//! when a later branch fixes different bits of the same word.
use super::{CaDiCaL, CaseMap, Cone, Lit, Satif, Var, Window, idx};
use crate::transys::TransysIf;
use std::collections::HashMap;

mod propagate;

const FREE_BITS: usize = 9;
const LANES: usize = (1 << FREE_BITS) / 64;
type Bits = [u64; LANES];

fn pattern(bit: usize) -> Bits {
    if bit < 6 {
        [super::packed::PATTERN[bit]; LANES]
    } else {
        std::array::from_fn(|j| if j >> (bit - 6) & 1 == 0 { 0 } else { !0 })
    }
}

#[derive(Default)]
pub(super) struct Tables(HashMap<Vec<Lit>, Option<Table>>);

struct Table {
    free: Vec<Var>,
    outputs: HashMap<usize, Bits>,
}

impl Table {
    fn build(
        w: &Window,
        groups: &[Cone],
        word: usize,
        pins: &[Lit],
        queue: &[usize],
    ) -> Option<Self> {
        // Retain only the interface across queries. A later request for
        // another internal wire can always fall back to the original CNF.
        let mut exposed = vec![false; w.stride];
        for &i in queue {
            exposed[i] = true;
        }
        for v in w.ts.latch() {
            exposed[idx(w.ts.next(v.lit()))] = true;
        }
        for (i, c) in groups.iter().enumerate().skip(1) {
            if c.word == 0 {
                for &v in w.ts.rel.dep(Var::new(i)) {
                    exposed[usize::from(v)] = true;
                }
            }
        }
        let mut free = vec![];
        let mut outputs = HashMap::new();
        let mut values = vec![[0u64; LANES]; w.stride];
        for (i, c) in groups.iter().enumerate().skip(1) {
            if c.word != word {
                continue;
            }
            let v = Var::new(i);
            values[i] = if w.ts.rel[v].is_empty() {
                if let Some(l) = pins.iter().find(|l| l.var() == v) {
                    [if l.polarity() { !0 } else { 0 }; LANES]
                } else {
                    if free.len() == FREE_BITS {
                        return None;
                    }
                    free.push(v);
                    pattern(free.len() - 1)
                }
            } else {
                // A clause forces its output when all other literals are
                // false. Every lane must determine exactly one polarity.
                let mut forced = [[0u64; LANES]; 2];
                for clause in &w.ts.rel[v] {
                    let (&out, args) = clause.split_last()?;
                    let mut mask = [!0u64; LANES];
                    for &l in args {
                        let j = idx(l);
                        if j >= i || (j != 0 && groups[j].word != word) {
                            return None;
                        }
                        for (m, &x) in mask.iter_mut().zip(&values[j]) {
                            *m &= if l.polarity() { !x } else { x };
                        }
                    }
                    for (bits, m) in forced[usize::from(out.polarity())].iter_mut().zip(mask) {
                        *bits |= m;
                    }
                }
                if forced[0] != forced[1].map(|x| !x) {
                    return None;
                }
                forced[1]
            };
            if exposed[i] {
                outputs.insert(i, values[i]);
                if outputs.len() > 65_536 {
                    return None;
                }
            }
        }
        Some(Self { free, outputs })
    }
}

// Shannon expansion on the highest free bit. Repeat each half to fill
// the original table so equal functions share a literal at any depth.
fn encode(bits: Bits, free: &[Lit], solver: &mut CaDiCaL, known: &mut HashMap<Bits, Lit>) -> Lit {
    if let Some(&x) = known.get(&bits) {
        return x;
    }
    if let Some(&x) = known.get(&bits.map(|x| !x)) {
        return !x;
    }
    let (&select, rest) = free.split_last().unwrap();
    let shift = 1 << rest.len();
    let (low, high) = if shift >= 64 {
        let lane = shift / 64;
        (
            std::array::from_fn(|j| bits[j & !lane]),
            std::array::from_fn(|j| bits[j | lane]),
        )
    } else {
        let mask = pattern(rest.len())[0];
        (
            bits.map(|x| (x & !mask) | ((x & !mask) << shift)),
            bits.map(|x| (x & mask) | ((x & mask) >> shift)),
        )
    };
    let a = encode(low, rest, solver, known);
    if low == high {
        return a;
    }
    let b = encode(high, rest, solver, known);
    let result = solver.new_var().lit();
    for (disable, value) in [(select, a), (!select, b)] {
        solver.add_clause(&[disable, !result, value]);
        solver.add_clause(&[disable, result, !value]);
    }
    known.insert(bits, result);
    result
}

impl Tables {
    fn get(
        &mut self,
        w: &Window,
        groups: &[Cone],
        word: usize,
        pins: &[Lit],
        queue: &[usize],
    ) -> Option<&Table> {
        if !self.0.contains_key(pins) {
            if self.0.len() >= 8 {
                return None;
            }
            let table = Table::build(w, groups, word, pins, queue);
            self.0.insert(pins.to_vec(), table);
        }
        self.0.get(pins)?.as_ref()
    }

    pub(super) fn apply(
        &mut self,
        w: &Window,
        groups: &[Cone],
        roots: &[Lit],
        queue: &[usize],
        map: &mut CaseMap,
        solver: &mut CaDiCaL,
    ) -> Option<()> {
        let word = groups[*queue.first()?].word;
        let pins: Vec<_> = roots
            .iter()
            .copied()
            .filter(|&l| {
                groups.get(idx(l)).is_some_and(|c| c.word == word) && w.ts.rel[l.var()].is_empty()
            })
            .collect();
        if pins.len() < 32 - FREE_BITS {
            return None;
        }
        let table = self.get(w, groups, word, &pins, queue)?;
        if !queue.iter().all(|i| table.outputs.contains_key(i)) {
            return None;
        }

        // If any pin is missing from a later query, setting active to
        // false must leave every original signal unconstrained here.
        let active = solver.new_var().lit();
        let mut clause = vec![active];
        for l in pins {
            let v = map.vars[idx(l)];
            debug_assert!(!v.is_constant());
            clause.push(v.lit().not_if(l.polarity()));
        }
        solver.add_clause(&clause);
        let mut known = HashMap::from([([0; LANES], Lit::FALSE)]);
        let mut free = vec![];
        for (j, &v) in table.free.iter().enumerate() {
            let i = usize::from(v);
            if map.vars[i].is_constant() {
                map.bind(i, solver.new_var());
            }
            let x = map.vars[i].lit();
            known.insert(pattern(j), x);
            free.push(x);
        }
        for &i in queue {
            let x = map.vars[i].lit();
            let f = encode(table.outputs[&i], &free, solver, &mut known);
            solver.add_clause(&[!active, !x, f]);
            solver.add_clause(&[!active, x, !f]);
        }
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Transys, extend_cones};
    use super::*;

    fn word() -> (Transys, Vec<Lit>) {
        let mut ts = Transys::new();
        let leaves = (0..32)
            .map(|_| {
                let v = ts.new_var();
                ts.add_latch(v, None, v.lit());
                v.lit()
            })
            .collect();
        (ts, leaves)
    }

    #[test]
    fn every_assignment_to_nine_free_bits_selects_the_correct_output() {
        let (mut ts, xs) = word();
        let parity = xs[23..].iter().fold(xs[0], |x, &y| ts.rel.new_xor(x, !y));
        let out = ts.rel.new_ite(xs[25], parity, !xs[31]);
        let mut groups = Vec::new();
        extend_cones(&ts, 0, &mut groups);
        let w = Window::new(&ts);
        let mut tables = Tables::default();
        let mut map = CaseMap::default();
        for first in [false, true, false] {
            let mut solver = CaDiCaL::new();
            solver.new_var_to(Var::CONST);
            solver.add_clause(&[Lit::TRUE]);
            map.reset(w.stride);
            let mut pins = xs[..23].to_vec();
            pins[0] = xs[0].not_if(!first);
            let queue = [idx(parity), idx(out)];
            for i in pins.iter().map(|&x| idx(x)).chain(queue) {
                map.bind(i, solver.new_var());
            }
            tables
                .apply(&w, &groups, &pins, &queue, &mut map, &mut solver)
                .unwrap();
            let local = |x: Lit| map.vars[idx(x)].lit().not_if(!x.polarity());
            let mut assumptions: Vec<_> = pins.iter().copied().map(local).collect();
            for n in 0..512u32 {
                assumptions.truncate(pins.len());
                for (i, &x) in xs[23..].iter().enumerate() {
                    assumptions.push(local(x).not_if(n & (1 << i) == 0));
                }
                let odd = first ^ (n.count_ones() % 2 == 0);
                let expect = if n & 4 != 0 { odd } else { n & 256 == 0 };
                for (x, b) in [(parity, odd), (out, expect)] {
                    let expected = local(x).not_if(!b);
                    assumptions.push(!expected);
                    assert!(!solver.solve(&assumptions));
                    // Dropping even an irrelevant pin lets the activation
                    // literal go false, so these cores must keep every pin.
                    assert!(
                        assumptions[..pins.len()]
                            .iter()
                            .all(|&l| solver.unsat_has(l))
                    );
                    assumptions.pop();
                    assumptions.push(expected);
                }
                assert!(solver.solve(&assumptions));
            }
            // The table cannot justify a conflict without the pins.
            assumptions[0] = !assumptions[0];
            assumptions.pop();
            let last = assumptions.last_mut().unwrap();
            *last = !*last;
            assert!(solver.solve(&assumptions));
        }
        assert_eq!(tables.0.len(), 2);
    }

    #[test]
    fn too_many_free_bits_or_a_partial_definition_require_the_original_clauses() {
        let (mut ts, xs) = word();
        let partial = ts.new_var();
        ts.rel.add_rel(partial, &[[!xs[31], partial.lit()]]);
        let mut groups = Vec::new();
        extend_cones(&ts, 0, &mut groups);
        let w = Window::new(&ts);
        let queue = [idx(partial.lit())];
        for n in [22, 23] {
            assert!(Table::build(&w, &groups, 1, &xs[..n], &queue).is_none());
        }
        assert!(Table::build(&w, &groups, 1, &xs, &queue).is_some());
    }
}
