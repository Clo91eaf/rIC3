//! Check a proposed equality in just the top four levels of its cones.
//! Treating the cut inputs as free variables relaxes the phase formula.
//! Only UNSAT in both directions justifies substitution. SAT and budget
//! exhaustion leave the full definitions in the phase solver unchanged.

use super::{CaDiCaL, HashMap, Lit, Phase, Satif, Transys};
use logicrs::Var;

pub(super) struct Window {
    solver: CaDiCaL,
    vars: HashMap<Var, Var>,
    depth: HashMap<Var, usize>,
}

impl Window {
    pub(super) fn new() -> Self {
        let mut solver = CaDiCaL::without_inprocessing();
        solver.new_var_to(Var::CONST);
        solver.add_clause(&[Lit::TRUE]);
        Self {
            solver,
            vars: HashMap::from([(Var::CONST, Var::CONST)]),
            depth: HashMap::new(),
        }
    }

    fn intern(&mut self, l: Lit) -> Lit {
        let v = self
            .vars
            .entry(l.var())
            .or_insert_with(|| self.solver.new_var());
        v.lit().not_if(!l.polarity())
    }

    // Definitions can be shared between neighboring queries in one phase.
    // If a later cone reaches this gate at a shallower level, expand its
    // children further without adding its clauses a second time.
    fn load(&mut self, phase: &Phase, ts: &Transys, l: Lit, depth: usize) -> Lit {
        let local = self.intern(l);
        let old = self.depth.get(&l.var()).copied().unwrap_or_default();
        if old >= depth || l.var().is_constant() {
            return local;
        }
        self.depth.insert(l.var(), depth);
        for c in &ts.rel[l.var()] {
            // Reset::propose checked the topological order and output.
            let (&out, args) = c.as_slice().split_last().unwrap();
            let mut row = Vec::new();
            for &x in args {
                let child = self.load(phase, ts, phase.map(x), depth - 1);
                if old == 0 {
                    row.push(child);
                }
            }
            if old == 0 {
                row.push(self.intern(out));
                self.solver.add_clause(&row);
            }
        }
        local
    }

    pub(super) fn equivalent(&mut self, phase: &Phase, ts: &Transys, a: Lit, b: Lit) -> bool {
        if self.vars.len() > 1024 {
            *self = Self::new();
        }
        let x = self.load(phase, ts, a, 4);
        let y = self.load(phase, ts, b, 4);
        self.solver.solve_limited(&[x, !y], 10) == Some(false)
            && self.solver.solve_limited(&[!x, y], 10) == Some(false)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::transys::TransysIf;

    #[test]
    fn free_boundary_can_prevent_a_merge_but_cannot_force_one() {
        let mut ts = Transys::new();
        let a = ts.new_var();
        let b = ts.new_var();
        let alias = ts.new_var();
        ts.add_input(a);
        ts.add_input(b);
        ts.add_input(alias);
        let ab = ts.rel.new_and([a.lit(), !b.lit()]);
        let same = ts.rel.new_and([alias.lit(), !b.lit()]);
        let mut deep = ab;
        for _ in 0..5 {
            let i = ts.new_var();
            ts.add_input(i);
            let left = ts.rel.new_and([deep, i.lit()]);
            let right = ts.rel.new_and([deep, !i.lit()]);
            deep = ts.rel.new_or([left, right]);
        }
        let mut phase = Phase {
            sat: CaDiCaL::new(),
            repr: ts.rel.var_iter().map(|v| v.lit()).collect(),
        };
        phase.repr[usize::from(alias)] = a.lit();
        let mut window = Window::new();
        assert!(window.equivalent(&phase, &ts, ab, same));
        assert!(window.equivalent(&phase, &ts, !same, !ab));
        assert!(!window.equivalent(&phase, &ts, ab, a.lit()));
        assert!(!window.equivalent(&phase, &ts, a.lit(), ab));
        assert!(!window.equivalent(&phase, &ts, deep, ab));
        window.load(&phase, &ts, deep, 16);
        assert!(window.equivalent(&phase, &ts, deep, ab));
    }
}
