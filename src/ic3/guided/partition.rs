//! Rule out a bad state at distance two from *any* state. Abstract
//! large functions of a single word by dropping their defining clauses.
//! Each abstract model selects a case, not a concrete counterexample.
//! Restore definitions for the remaining cone before excluding a case.
use super::idx;
use crate::transys::{Transys, TransysIf};
use cadical::CaDiCaL;
use logicrs::{Lit, Var, satif::Satif};

struct Window<'a> {
    ts: &'a Transys,
    stride: usize,
    next: Vec<Option<Lit>>,
}

impl<'a> Window<'a> {
    fn new(ts: &'a Transys) -> Self {
        let stride = ts.rel.num_var();
        let mut next = vec![None; stride];
        for v in ts.latch() {
            next[usize::from(v)] = Some(ts.next(v.lit()));
        }
        Self { ts, stride, next }
    }

    // Substitute latches at frame boundaries. Each remaining gate and
    // input has a distinct variable in each frame. Constants are shared.
    fn at(&self, mut l: Lit, mut k: usize) -> Lit {
        while k > 0 {
            let Some(x) = self.next[idx(l)] else { break };
            l = x.not_if(!l.polarity());
            k -= 1;
        }
        if idx(l) == 0 {
            l
        } else {
            Var::new(k * self.stride + idx(l))
                .lit()
                .not_if(!l.polarity())
        }
    }

    // The grouping affects only which clauses we omit and which
    // predicates to split on. No word-level semantics are assumed.
    fn abstraction(&self) -> (Vec<Vec<Lit>>, Vec<Lit>) {
        let ts = self.ts;
        let n = self.stride;
        let mut group = vec![0; n];
        let mut size = vec![0usize; n];
        let mut refs = vec![0usize; n];
        let prefix = ts.latch.len() % 32;
        for (j, v) in ts.latch().skip(prefix).enumerate() {
            group[usize::from(v)] = 1 + j / 32;
        }
        for (v, _) in ts.rel.iter().skip(1) {
            let i = usize::from(v);
            let mut word = None;
            for &d in ts.rel.dep(v) {
                let j = usize::from(d);
                size[i] = (size[i] + size[j] + 1).min(161);
                let g = group[j];
                word = Some(if word.is_none_or(|x| x == g) { g } else { 0 });
            }
            if let Some(g) = word {
                group[i] = g;
            }
        }
        let bad = self.at(ts.bad[0], 2);
        let mut cnf = vec![vec![bad], vec![Lit::TRUE]];
        let mut needed = vec![false; 3 * n];
        needed[idx(bad)] = true;
        for i in (1..3 * n).rev() {
            if !needed[i] {
                continue;
            }
            let j = i % n;
            if group[j] != 0 && size[j] > 160 {
                continue;
            }
            let v = Var::new(j);
            for c in &ts.rel[v] {
                cnf.push(c.iter().map(|&l| self.at(l, i / n)).collect());
            }
            for &d in ts.rel.dep(v) {
                let m = idx(self.at(d.lit(), i / n));
                needed[m] = true;
                if i < n && group[j] == 0 && group[m] != 0 {
                    refs[m] += 1;
                }
            }
        }
        // Shared predicates that feed mixed-word logic often select
        // program branches. Include one input word to distinguish actions.
        let mut guards: Vec<_> = ts
            .rel
            .var_iter_woc()
            .filter(|&v| {
                let j = usize::from(v);
                refs[j] >= 10 && (5..=160).contains(&size[j])
            })
            .map(|v| v.lit())
            .collect();
        guards.extend(ts.input().take(32).map(|v| v.lit()));
        (cnf, guards)
    }

    // Values are either case assumptions or consequences of unit
    // propagation. A clause satisfied by these values needs no further
    // expansion. An omitted clause can only weaken the query.
    fn excluded(&self, vals: &[i8], stop: &impl Fn() -> bool) -> bool {
        let mut solver = CaDiCaL::new();
        solver.new_var_to(Var::CONST);
        solver.add_clause(&[Lit::TRUE]);
        let mut map = vec![None; vals.len()];
        let mut stack: Vec<_> = vals
            .iter()
            .enumerate()
            .filter_map(|(i, &b)| (b != 0).then_some(i))
            .collect();
        let mut clause = vec![];
        let mut steps = 0;
        while let Some(i) = stack.pop() {
            steps += 1;
            if steps % 4096 == 0 && stop() {
                return false;
            }
            let v = Var::new(i % self.stride);
            'clause: for c in &self.ts.rel[v] {
                clause.clear();
                for &l in c {
                    let a = self.at(l, i / self.stride);
                    match value(vals, a) {
                        1 => continue 'clause,
                        0 => clause.push(a),
                        _ => (),
                    }
                }
                for l in &mut clause {
                    let j = idx(*l);
                    let x = map[j].get_or_insert_with(|| {
                        stack.push(j);
                        solver.new_var().lit()
                    });
                    *l = x.not_if(!l.polarity());
                }
                solver.add_clause(&clause);
            }
        }
        solver.solve_limited(&[], 100_000) == Some(false)
    }

    fn base(&self, stop: &impl Fn() -> bool) -> Option<()> {
        let mut vals = vec![0; 2 * self.stride];
        set(&mut vals, Lit::TRUE);
        for v in self.ts.latch() {
            if let Some(init) = self.ts.init(v) {
                set(&mut vals, v.lit().not_if(!init.try_constant()?));
            }
        }
        for k in 0..2 {
            let bad = self.at(self.ts.bad[0], k);
            if value(&vals, bad) < 0 {
                continue;
            }
            let old = vals[idx(bad)];
            set(&mut vals, bad);
            if !self.excluded(&vals, stop) {
                return None;
            }
            vals[idx(bad)] = old;
        }
        Some(())
    }
}

fn value(vals: &[i8], l: Lit) -> i8 {
    if l.polarity() {
        vals[idx(l)]
    } else {
        -vals[idx(l)]
    }
}
fn set(vals: &mut [i8], l: Lit) {
    vals[idx(l)] = if l.polarity() { 1 } else { -1 };
}

fn propagate(cnf: &[Vec<Lit>], vals: &mut [i8]) -> Option<()> {
    for _ in 0..30 {
        let mut changed = false;
        'clause: for c in cnf.iter().chain(cnf.iter().rev()) {
            let mut unit = None;
            for &l in c {
                match value(vals, l) {
                    1 => continue 'clause,
                    0 if unit.replace(l).is_some() => continue 'clause,
                    _ => (),
                }
            }
            set(vals, unit?);
            changed = true;
        }
        if !changed {
            break;
        }
    }
    Some(())
}

pub(super) fn prove(ts: &Transys, stop: impl Fn() -> bool) -> Option<usize> {
    if ts.bad.len() != 1 || stop() {
        return None;
    }
    let window = Window::new(ts);
    let (mut cnf, guards) = window.abstraction();
    // Reuse unit consequences common to all branches. Keep the original
    // variables for expanding gates, even when a clause is now satisfied.
    let mut fixed = vec![0; 3 * window.stride];
    if propagate(&cnf, &mut fixed).is_none() {
        window.base(&stop)?;
        return Some(0);
    }

    // The abstraction emits definitions from outputs to inputs. Once a
    // clause is satisfied, it no longer requires the definitions of its
    // inputs. Keep residual clauses of fixed gates and follow the inputs
    // of guards and retained clauses. Dropping any extra definition only
    // weakens this query. excluded() still uses the original circuit.
    let mut needed = vec![false; fixed.len()];
    for &g in &guards {
        needed[idx(g)] = true;
    }
    cnf.retain_mut(|c| {
        let output = idx(*c.last().unwrap());
        if (fixed[output] == 0 && !needed[output]) || c.iter().any(|&l| value(&fixed, l) > 0) {
            return false;
        }
        c.retain(|&l| value(&fixed, l) == 0);
        for &l in c.iter() {
            needed[idx(l)] = true;
        }
        true
    });
    drop(needed);

    let mut solver = CaDiCaL::new();
    solver.new_var_to(Var::CONST);
    let mut map = vec![None; 3 * window.stride];
    let mut remap = |l: Lit, s: &mut CaDiCaL| {
        map[idx(l)]
            .get_or_insert_with(|| s.new_var().lit())
            .not_if(!l.polarity())
    };
    let mut clause = vec![];
    for c in &cnf {
        clause.clear();
        clause.extend(c.iter().map(|&l| remap(l, &mut solver)));
        solver.add_clause(&clause);
    }
    let split: Vec<_> = guards.iter().map(|&l| remap(l, &mut solver)).collect();
    // Satisfied clauses were removed, so pass known guard values explicitly.
    for (&g, &a) in guards.iter().zip(&split) {
        let b = value(&fixed, g);
        if b != 0 {
            solver.add_clause(&[a.not_if(b < 0)]);
        }
    }
    drop(map);

    let mut vals = fixed.clone();
    for cases in 0..128 {
        if stop() {
            return None;
        }
        if !solver.solve_limited(&[], 20_000)? {
            window.base(&stop)?;
            return Some(cases);
        }
        vals.copy_from_slice(&fixed);
        let mut block = vec![];
        for (&g, &a) in guards.iter().zip(&split) {
            let b = solver.sat_value(a)?;
            if value(&fixed, g.not_if(!b)) < 0 {
                return None;
            }
            block.push(a.not_if(b));
            set(&mut vals, g.not_if(!b));
        }
        propagate(&cnf, &mut vals)?;
        if !window.excluded(&vals, &stop) {
            return None;
        }
        solver.add_clause(&block);
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn require_both_initial_steps_and_every_control_case() {
        let mut ts = Transys::new();
        let i = ts.new_var();
        ts.add_input(i);
        let x = ts.new_var();
        let y = ts.new_var();
        ts.add_latch(x, Some(Lit::FALSE), Lit::FALSE);
        ts.add_latch(y, Some(Lit::FALSE), x.lit());
        ts.bad.push(y.lit());
        assert_eq!(prove(&ts, || false), Some(0));
        assert_eq!(prove(&ts, || true), None);
        ts.init.insert(y, Lit::TRUE);
        assert_eq!(prove(&ts, || false), None);
        ts.init.insert(y, Lit::FALSE);
        ts.init.insert(x, Lit::TRUE);
        assert_eq!(prove(&ts, || false), None);
        ts.init.insert(x, Lit::FALSE);
        ts.next.insert(x, i.lit());
        assert_eq!(prove(&ts, || false), None);
    }

    #[test]
    fn fixed_input_guard_does_not_hide_an_error_at_step_two() {
        for polarity in [false, true] {
            let mut ts = Transys::new();
            let i = ts.new_var();
            ts.add_input(i);
            let x = ts.new_var();
            let y = ts.new_var();
            ts.add_latch(x, Some(Lit::FALSE), i.lit().not_if(polarity));
            ts.add_latch(y, Some(Lit::FALSE), x.lit());
            ts.bad.push(y.lit());
            // All clauses disappear under unit propagation. The guard
            // still has a feasible assignment yielding bad at step two.
            assert_eq!(prove(&ts, || false), None);
        }
    }

    #[test]
    fn restore_dropped_logic_before_excluding_a_case() {
        let mut ts = Transys::new();
        let i = ts.new_var();
        ts.add_input(i);
        let a1 = ts.new_var();
        let a2 = ts.new_var();
        ts.add_latch(a1, Some(Lit::FALSE), i.lit());
        ts.add_latch(a2, Some(Lit::FALSE), a1.lit());
        let mut block = vec![];
        for _ in 0..32 {
            let x = ts.new_var();
            ts.add_latch(x, Some(Lit::FALSE), x.lit());
            block.push(x.lit());
        }
        let mut a = block[0];
        for &l in block[2..].iter().cycle().take(90) {
            a = ts.rel.new_xor(a, l);
        }
        let both = ts.rel.new_and([a, block[1]]);
        let wrong = ts.rel.new_and([both, !a]);
        ts.bad.push(ts.rel.new_and([wrong, a2.lit()]));
        assert_eq!(prove(&ts, || false), Some(1));
        ts.bad[0] = ts.rel.new_and([!wrong, a2.lit()]);
        assert_eq!(prove(&ts, || false), None);
    }
}
