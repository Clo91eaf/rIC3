//! Incremental witness search for input-driven transitions.
//! Propagation fixes the entry state and simplifies the validity predicate.
//! Only allocate variables for residual clauses, data crossing a frame
//! boundary, and the property. Guesses may prune legal executions, so a
//! failed query carries no information back to IC3.
pub(super) mod composition;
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
    fn new(ts: &Transys) -> Self {
        Self {
            mapping: vec![None; ts.rel.num_var()],
            visited: vec![false; ts.rel.num_var()],
        }
    }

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
    unroll(ts, valid, &[], 7, 1500, stop)
}

// Composed programs can have several distinct error locations. Detect
// these by evaluating the property on a small set of input-driven
// control bits. Try the first nonzero, non-error location as a loop
// header. It is only a hint, and we check for an exit before fixing it.
pub(super) fn location(ts: &Transys) -> Option<Vec<Lit>> {
    let deps = ts.rel.fanins([ts.bad[0].var()]);
    let controls: Vec<_> = ts
        .latch()
        .filter(|v| deps.contains(v) && ts.input.contains(&ts.next(v.lit()).var()))
        .map(|v| v.lit())
        .collect();
    if !(2..=6).contains(&controls.len()) || deps.len() > 64 {
        return None;
    }
    let mut prop = Prop::new(ts);
    let mut exits = 0;
    let mut header = None;
    for x in 0..(1usize << controls.len()) {
        prop.reset();
        for v in ts
            .latch()
            .filter(|v| deps.contains(v) && !controls.contains(&v.lit()))
        {
            // Other property registers are assumed active in the loop.
            prop.set(v.lit());
        }
        let cube: Vec<_> = controls
            .iter()
            .rev()
            .enumerate()
            .map(|(i, &l)| l.not_if(x & (1 << i) == 0))
            .collect();
        for &l in &cube {
            prop.set(l);
        }
        match prop.eval(ts.bad[0], 0) {
            1 => exits += 1,
            -1 if x > 0 && header.is_none() => header = Some(cube),
            0 => return None,
            _ => {}
        }
    }
    if exits < 2 {
        return None;
    }
    header
}

pub(super) fn branch(
    ts: &Transys,
    valid: Lit,
    header: &[Lit],
    stop: impl Fn() -> bool,
) -> Option<BlCex> {
    unroll(ts, valid, header, 20, 8000, stop)
}

fn unroll(
    ts: &Transys,
    valid: Lit,
    header: &[Lit],
    depth: usize,
    conflicts: i32,
    stop: impl Fn() -> bool,
) -> Option<BlCex> {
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
            (header.is_empty() && !driven[idx(v.lit())] && if wide { i % 32 < 28 } else { i < 29 })
                .then_some(!v.lit())
        })
        .collect::<Vec<_>>();
    let mut frame = Frame::new(ts);
    let mut steps = vec![];
    for k in 0..=depth {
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
            if solver.solve_limited(&[b], conflicts) == Some(true) {
                steps.push((state, frame.inputs(&prop)));
                return replay(ts, &solver, steps);
            }
        }
        if k == depth || stop() {
            return None;
        }
        if k >= 2 && !header.iter().all(|&l| prop.force(l)) {
            return None;
        }
        if !prop.force(valid) || !prop.propagate() {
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
    fn check_for_exits_before_restricting_the_loop_header() {
        let mut ts = Transys::new();
        let a = ts.new_var();
        let b = ts.new_var();
        ts.add_input(a);
        ts.add_input(b);
        let x = ts.new_var();
        let y = ts.new_var();
        ts.add_latch(x, Some(Lit::TRUE), a.lit());
        ts.add_latch(y, Some(Lit::TRUE), b.lit());
        let mut delay = Lit::TRUE;
        for _ in 0..10 {
            let q = ts.new_var();
            ts.add_latch(q, Some(Lit::FALSE), delay);
            delay = q.lit();
        }
        let toggle = ts.rel.new_xor(b.lit(), delay);
        let valid = ts.rel.new_and([a.lit(), toggle]);
        ts.bad.push(ts.rel.new_xor(x.lit(), y.lit()));
        let header = location(&ts).unwrap();
        assert!(branch(&ts, valid, &header, || true).is_none());
        let trace = branch(&ts, valid, &header, || false).unwrap();
        assert_eq!(trace.len(), 12);
        assert_eq!(trace.replay_complete(&ts, true), Some(0));
        ts.bad[0] = ts.rel.new_and([x.lit(), !y.lit()]);
        assert!(location(&ts).is_none());
    }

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
