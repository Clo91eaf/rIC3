//! Incremental witness search for input-driven transitions.
//! Propagation fixes the entry state and simplifies the validity predicate.
//! Only allocate variables for residual clauses, data crossing a frame
//! boundary, and the property. Guesses may prune legal executions, so a
//! failed query carries no information back to IC3.
use super::{Prop, idx};
use crate::{
    BlCex,
    transys::{Transys, TransysIf},
};
use cadical::CaDiCaL;
use logicrs::{Lit, satif::Satif};

struct Frame {
    mapping: Vec<Option<Lit>>,
    visited: Vec<bool>,
}

impl Frame {
    fn map(&mut self, solver: &mut CaDiCaL, l: Lit) -> Lit {
        self.mapping[idx(l)]
            .get_or_insert_with(|| solver.new_var().lit())
            .not_if(!l.polarity())
    }

    // Known gates disappear from downstream clauses. Start from every
    // unresolved justification as well, including gates forced backwards.
    fn emit(&mut self, prop: &Prop, solver: &mut CaDiCaL, mut roots: Vec<Lit>) -> Option<()> {
        roots.extend_from_slice(&prop.pending);
        self.visited.fill(false);
        let mut clause = Vec::new();
        while let Some(a) = roots.pop() {
            if std::mem::replace(&mut self.visited[idx(a)], true) {
                continue;
            }
            'clause: for c in &prop.ts.rel[a.var()] {
                clause.clear();
                for &x in c.iter() {
                    match prop.get(x) {
                        1 => continue 'clause,
                        0 => clause.push(x),
                        _ => (),
                    }
                }
                if clause.is_empty() {
                    return None;
                }
                roots.extend_from_slice(&clause);
                for l in &mut clause {
                    *l = self.map(solver, *l);
                }
                solver.add_clause(&clause);
            }
        }
        Some(())
    }

    fn inputs(&self, prop: &Prop) -> Vec<Lit> {
        prop.ts
            .input()
            .map(|v| match prop.get(v.lit()) {
                0 => self.mapping[idx(v.lit())].unwrap_or(Lit::FALSE),
                b => Lit::constant(b > 0),
            })
            .collect()
    }
}

fn replay(ts: &Transys, solver: &CaDiCaL, steps: Vec<(Vec<Lit>, Vec<Lit>)>) -> Option<BlCex> {
    let mut trace = BlCex::new();
    let value = |l| solver.sat_value(l).unwrap_or(false);
    for (state, input) in steps {
        trace.state.push(
            ts.latch()
                .zip(state)
                .map(|(v, l)| v.lit().not_if(!value(l)))
                .collect(),
        );
        trace.input.push(
            ts.input()
                .zip(input)
                .map(|(v, l)| v.lit().not_if(!value(l)))
                .collect(),
        );
    }
    (trace.replay_complete(ts, true) == Some(0)).then_some(trace)
}

pub(super) fn search(ts: &Transys, valid: Lit, stop: impl Fn() -> bool) -> Option<BlCex> {
    if stop() || ts.init.values().any(|l| l.try_constant().is_none()) {
        return None;
    }
    let mut prop = Prop::new(ts);
    let mut solver = CaDiCaL::new();
    solver.new_var_to(logicrs::Var::CONST);
    solver.add_clause(&[Lit::TRUE]);
    let mut state = ts
        .latch()
        .map(|v| ts.init(v).unwrap_or_else(|| solver.new_var().lit()))
        .collect::<Vec<_>>();
    let mut driven = vec![false; ts.rel.num_var()];
    for l in ts.next.values() {
        driven[idx(*l)] = true;
    }
    // Sample small words, leaving every register driver unrestricted.
    // With few independent inputs sample only the first word.
    let wide = ts.input.len() >= 4 * ts.latch.len();
    let sparse = ts
        .input()
        .enumerate()
        .filter_map(|(i, v)| {
            (!driven[idx(v.lit())] && if wide { i % 32 < 28 } else { i < 29 }).then_some(!v.lit())
        })
        .collect::<Vec<_>>();
    let mut frame = Frame {
        mapping: vec![None; ts.rel.num_var()],
        visited: vec![false; ts.rel.num_var()],
    };
    let mut steps = vec![];
    for k in 0..=7 {
        if stop() {
            return None;
        }
        prop.reset();
        frame.mapping.fill(None);
        frame.mapping[0] = Some(Lit::FALSE);
        for (v, &l) in ts.latch().zip(&state) {
            frame.mapping[idx(v.lit())] = Some(l);
            if let Some(x) = l.try_constant() {
                prop.set(v.lit().not_if(!x));
            }
        }
        for &l in &sparse {
            prop.set(l);
        }
        let bad = ts.bad[0];
        // Test the property before demanding a valid outgoing transition.
        if prop.eval(bad, 0) >= 0 && k >= 2 {
            frame.emit(&prop, &mut solver, vec![bad])?;
            let b = if prop.get(bad) > 0 {
                Lit::TRUE
            } else {
                frame.map(&mut solver, bad)
            };
            if solver.solve_limited(&[b], 1500) == Some(true) {
                steps.push((state, frame.inputs(&prop)));
                return replay(ts, &solver, steps);
            }
        }
        if k == 7 || stop() || !prop.force(valid) || !prop.propagate() {
            return None;
        }
        let mut roots = vec![];
        let mut next = Vec::with_capacity(state.len());
        for v in ts.latch() {
            let l = ts.next(v.lit());
            let a = prop.eval(l, 0);
            if a == 0 {
                roots.push(l);
                next.push(frame.map(&mut solver, l));
            } else {
                next.push(Lit::constant(a > 0));
            }
        }
        // A constant discovered here can also constrain an earlier frame.
        for &i in &prop.changed {
            if let Some(l) = frame.mapping[i] {
                solver.add_clause(&[l.not_if(prop.val[i] < 0)]);
            }
        }
        frame.emit(&prop, &mut solver, roots)?;
        steps.push((state, frame.inputs(&prop)));
        state = next;
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn crosses_frames_and_rejects_a_spurious_path() {
        let mut ts = Transys::new();
        let choice = ts.new_var();
        ts.add_input(choice);
        let x = ts.new_var();
        let y = ts.new_var();
        let ok = ts.new_var();
        let different = ts.rel.new_xor(x.lit(), choice.lit());
        let valid = ts.rel.new_and([ok.lit(), different]);
        ts.add_latch(x, None, choice.lit());
        ts.add_latch(y, Some(Lit::FALSE), x.lit());
        ts.add_latch(ok, Some(Lit::TRUE), valid);
        ts.bad.push(ts.rel.new_and([ok.lit(), y.lit(), !x.lit()]));
        assert!(search(&ts, valid, || true).is_none());
        let trace = search(&ts, valid, || false).unwrap();
        assert_eq!(trace.len(), 3);
        assert_eq!(trace.replay_complete(&ts, true), Some(0));
        ts.constraint.push(!choice.lit());
        assert!(search(&ts, valid, || false).is_none());
    }
}
