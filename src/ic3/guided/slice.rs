//! Residual SAT queries for input-driven transitions.
//! Propagation fixes the entry state and simplifies the validity predicate.
//! Only allocate variables for residual clauses, data crossing a frame
//! boundary, and the property. Witness search may prune legal executions.
//! The separate induction check covers all assignments without guesses.
pub(super) mod composition;
use super::{Prop, idx};
use crate::{
    BlCex,
    transys::{Transys, TransysIf},
};
use cadical::CaDiCaL;
use logicrs::{Lit, Var, satif::Satif};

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

fn location_cube(t: &Transys, bits: usize, pc: usize) -> Vec<Lit> {
    t.latch()
        .take(bits + 2)
        .enumerate()
        .map(|(i, v)| v.lit().not_if(i >= 2 && pc >> (bits + 1 - i) & 1 == 0))
        .collect()
}

// Check one-step closure by specializing the two leading latches and
// then the location bits. Their meaning affects only the size of the
// residual SAT instances. Only a complete cube proved elsewhere can
// be omitted. The hints need not cover all ways to violate the property.
pub(in crate::ic3) fn verify_step(
    t: &Transys,
    bits: usize,
    region: &[Lit],
    hints: &[Lit],
    stop: &impl Fn() -> bool,
) -> Option<()> {
    if t.latch.len() < 2 || t.bad.len() != 1 || bits > 6 {
        return None;
    }
    let v = t.latch[0].lit();
    let bad = t.bad[0];
    let l = t.latch().map(|v| v.lit()).collect::<Vec<_>>();
    let mut p = Prop::new(t);
    let mut p2 = Prop::new(t);
    // Partition on the validity and reset bits. With both high, check
    // every location except the cube already covered by backward closure.
    let reset = l[1];
    let cases = [vec![!v, !reset], vec![!v, reset], vec![v, !reset]]
        .into_iter()
        .chain(
            (0..(1usize << bits))
                .map(|pc| location_cube(t, bits, pc))
                .filter(|cube| cube.as_slice() != region),
        );
    for case in cases {
        if stop() {
            return None;
        }
        p.reset();
        p2.reset();
        for x in case {
            p.set(x);
        }
        // Only evaluate consequences of this case. Every unresolved
        // successor latch is tied to its actual driver in the first frame.
        if p.eval(bad, 0) > 0 {
            continue;
        }
        let mut s = CaDiCaL::new();
        s.new_var_to(Var::CONST);
        s.add_clause(&[Lit::TRUE]);
        let mut a = Frame::new(t);
        let mut b = Frame::new(t);
        let mut roots = vec![bad];
        for &x in &l {
            let y = t.next(x);
            let z = p.eval(y, 0);
            if z != 0 {
                p2.set(x.not_if(z < 0));
            } else {
                roots.push(y);
                b.mapping[idx(x)] = Some(a.map(&mut s, y));
            }
        }
        let out = p2.eval(bad, 0);
        if out < 0 {
            continue;
        }
        if p.get(bad) == 0 {
            let q = a.map(&mut s, bad);
            s.add_clause(&[!q]);
        }
        if out == 0 {
            let q = b.map(&mut s, bad);
            s.add_clause(&[q]);
        }
        a.emit(&p, &mut s, roots)?;
        let mut terms = vec![];
        for &h in hints {
            if p2.eval(h, 0) == 0 {
                terms.push(b.map(&mut s, h));
            }
        }
        let mut goals = vec![bad];
        goals.extend_from_slice(hints);
        b.emit(&p2, &mut s, goals)?;

        // Split a wide disjunction into cheaper subqueries. Only add a
        // unit after refuting it under the complete violation query.
        let limit = if hints.is_empty() { 20000 } else { 40000 };
        for term in terms {
            if stop() || s.solve_limited(&[term], limit)? {
                return None;
            }
            s.add_clause(&[!term]);
        }
        if stop() || s.solve_limited(&[], limit)? {
            return None;
        }
    }
    Some(())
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
    fn step_with_partial_hints_matches_exhaustive_successors() {
        // Each bit of table is the next data bit for (pc, data, input).
        // The two leading latches remain unconstrained by the property.
        for table in 0..256 {
            let mut ts = Transys::new();
            let input = ts.new_var();
            ts.add_input(input);
            for _ in 0..2 {
                let x = ts.new_var();
                ts.add_latch(x, None, x.lit());
            }
            let pc = ts.new_var();
            let data = ts.new_var();
            ts.add_latch(pc, None, !input.lit());
            let vars = [input, data, pc];
            let mut rows = vec![];
            for k in 0..8 {
                if table & (1 << k) != 0 {
                    rows.push(
                        ts.rel.new_and(
                            vars.iter()
                                .enumerate()
                                .map(|(j, v)| v.lit().not_if(k & (1 << j) == 0)),
                        ),
                    );
                }
            }
            let next = ts.rel.new_or(rows);
            ts.add_latch(data, None, next);
            let bad = ts.rel.new_and([pc.lit(), data.lit()]);
            ts.bad.push(bad);
            let closed = (0..8).all(|k| k >= 6 || k & 1 != 0 || table & (1 << k) == 0);
            let hints = [!data.lit(), input.lit()];
            assert_eq!(
                verify_step(&ts, 1, &[], &hints, &|| false).is_some(),
                closed,
                "table {table}"
            );
        }
    }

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
