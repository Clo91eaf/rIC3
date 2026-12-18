//! Simulate unit propagation on the folded conjunctions for all assignments
//! to one word at once. Other words stay unknown. Every lane has separate
//! evidence for true and false, so a contradiction can discard that lane.
use super::super::cofactor::Cofactors;
use super::{Bits, CaseMap, Cone, FREE_BITS, LANES, Lit, Tables, Var, Window, idx};

#[derive(Clone, Copy, Default)]
struct Facts {
    yes: Bits,
    no: Bits,
}

impl Facts {
    fn signed(self, positive: bool) -> Self {
        if positive {
            self
        } else {
            Self {
                yes: self.no,
                no: self.yes,
            }
        }
    }

    fn merge(&mut self, other: Self, conflicts: &mut Bits) {
        for (j, mask) in conflicts.iter_mut().enumerate() {
            self.yes[j] |= other.yes[j];
            self.no[j] |= other.no[j];
            *mask |= self.yes[j] & self.no[j];
        }
    }
}

fn propagate(
    c: &Cofactors,
    map: &CaseMap,
    gates: &[usize],
    roots: &[Lit],
    values: &mut [Facts],
) -> bool {
    let at = |i: usize| usize::from(map.vars[i]);
    let read = |values: &[Facts], l: Lit| values[at(idx(l))].signed(l.polarity());
    let mut conflicts = [0; LANES];
    let required = Facts {
        yes: [!0; LANES],
        no: [0; LANES],
    };
    for &l in roots {
        values[at(idx(l))].merge(required.signed(l.polarity()), &mut conflicts);
    }
    // A fixed budget only affects how often we fall back to SAT.
    for _ in 0..2 {
        for &i in gates {
            let mut out = required;
            for &l in c.conjunction(i).unwrap() {
                let x = read(values, l);
                for j in 0..LANES {
                    out.yes[j] &= x.yes[j];
                    out.no[j] |= x.no[j];
                }
            }
            values[at(i)].merge(out, &mut conflicts);
        }
        for &i in gates.iter().rev() {
            let out = values[at(i)];
            if out.yes == [0; LANES] && out.no == [0; LANES] {
                continue;
            }
            // True forces every argument. False forces an argument low
            // where every other argument is already true.
            let args = c.conjunction(i).unwrap();
            for (k, &l) in args.iter().enumerate() {
                let mut x = out;
                if args.len() <= 6 {
                    for (t, &a) in args.iter().enumerate() {
                        if t != k {
                            let other = read(values, a);
                            for j in 0..LANES {
                                x.no[j] &= other.yes[j];
                            }
                        }
                    }
                } else {
                    // Avoid quadratic work on wide gates.
                    x.no = [0; LANES];
                }
                values[at(idx(l))].merge(x.signed(l.polarity()), &mut conflicts);
            }
        }
        if conflicts == [!0; LANES] {
            return true;
        }
    }
    false
}

impl Tables {
    pub(in super::super) fn refutes(
        &mut self,
        w: &Window,
        groups: &[Cone],
        roots: &[Lit],
        c: &Cofactors,
        map: &mut CaseMap,
    ) -> bool {
        let mut pins = vec![vec![]; 1 + w.ts.latch.len().div_ceil(32)];
        for &l in roots {
            if let Some(g) = groups.get(idx(l))
                && g.word != 0
                && let Some(fixed) = pins.get_mut(g.word)
                && w.ts.rel[l.var()].is_empty()
            {
                fixed.push(l);
            }
        }
        let mut values = Vec::new();
        let mut inputs = Vec::new();
        let mut gates = Vec::new();
        for (word, fixed) in pins.iter().enumerate() {
            if !(32 - FREE_BITS..32).contains(&fixed.len()) {
                continue;
            }
            let Some(table) = self.get(w, groups, word, fixed, &[]) else {
                continue;
            };
            if values.is_empty() {
                // Temporarily use the case map for dense simulation slots.
                // solve_case resets it before allocating SAT variables.
                map.reset(c.size());
                values.push(Facts::default());
                let mut pending = roots.to_vec();
                while let Some(l) = pending.pop() {
                    let i = idx(l);
                    if !map.vars[i].is_constant() {
                        continue;
                    }
                    map.bind(i, Var::new(values.len()));
                    values.push(Facts::default());
                    if let Some(args) = c.conjunction(i) {
                        gates.push(i);
                        pending.extend_from_slice(args);
                    } else {
                        inputs.push(i);
                    }
                }
                gates.sort_unstable();
            } else {
                // Different words enumerate unrelated assignments.
                values.fill(Facts::default());
            }
            for &i in &inputs {
                if let Some(&yes) = table.outputs.get(&i) {
                    values[usize::from(map.vars[i])] = Facts {
                        yes,
                        no: yes.map(|x| !x),
                    };
                }
            }
            if propagate(c, map, &gates, roots, &mut values) {
                return true;
            }
        }
        false
    }
}
