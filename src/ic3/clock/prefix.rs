//! Look for a failure on a legal clock prefix before initializing IC3.
//! The local expansion guesses a function even for partial relations.
//! Only a replay on the unchanged transition system can return a witness.
use super::{
    phase,
    symbolic::{Circuit, Wire, index},
};
use crate::{
    BlCex,
    ic3::sim::Simulation,
    transys::{Transys, TransysIf},
};
use logicrs::{Lit, satif::Satif};

pub(in crate::ic3) fn eligible(ts: &Transys) -> bool {
    ts.latch.len() >= 4096
        && ts.rel.num_var() <= 300_000
        && ts.input.len() <= 1024
        && (1..=128).contains(&ts.constraint.len())
        && ts.init.len() < ts.latch.len()
        && ts.init.len() * 8 > ts.latch.len()
        && ts.bad.len() == 1
        && ts.justice.is_empty()
        && phase(ts).is_some()
}

struct Prefix<'a> {
    ts: &'a Transys,
    next: Vec<Lit>,
    values: Vec<Vec<Wire>>,
    known: Vec<Wire>,
    circuit: Circuit,
}
impl Prefix<'_> {
    fn read(&self, a: Wire) -> Wire {
        self.known
            .get(index(a))
            .filter(|&&v| v < 2)
            .map_or(a, |&v| v ^ (a & 1))
    }
    // After saving a constraint in the prefix condition, simplify future
    // reads of that signal, including its uses through latch drivers.
    fn force(&mut self, root: Wire) {
        self.known.resize(self.circuit.gates.len(), 2);
        let mut stack = vec![root];
        while let Some(a) = stack.pop() {
            if self.read(a) < 2 {
                continue;
            }
            self.known[index(a)] = 1 ^ (a & 1);
            if index(a) > self.circuit.leaves {
                let [x, y] = self.circuit.gates[index(a)];
                if a & 1 == 0 {
                    stack.extend([x, y]);
                } else if self.read(x) == 1 {
                    stack.push(y ^ 1);
                } else if self.read(y) == 1 {
                    stack.push(x ^ 1);
                }
            }
        }
    }
    // Follow next-state references only for gates demanded by the property
    // or environment. A positive output clause contributes the conjunction
    // of its negated inputs, as in the concrete simulator.
    fn resolve(&mut self, t: usize, l: Lit, depth: usize) -> Option<Wire> {
        let i = usize::from(l.var());
        if depth > (if cfg!(debug_assertions) { 128 } else { 768 })
            || self.circuit.gates.len() > 1_000_000
        {
            return None;
        }
        if self.values[t][i] == Wire::MAX {
            let v = if !self.next[i].is_none() {
                self.resolve(t.checked_sub(1)?, self.next[i], depth + 1)?
            } else {
                let clauses = &self.ts.rel[l.var()];
                if clauses.is_empty() {
                    return None;
                }
                let mut v = 0;
                for c in clauses {
                    let (&out, args) = c.as_slice().split_last()?;
                    if !out.polarity() {
                        continue;
                    }
                    let mut term = 1;
                    for &x in args {
                        let wire = self.resolve(t, !x, depth + 1)?;
                        term = self.circuit.and(term, wire);
                        if term == 0 {
                            break;
                        }
                    }
                    v = self.circuit.or(v, term);
                    if v == 1 {
                        break;
                    }
                }
                v
            };
            self.values[t][i] = v;
        }
        Some(self.read(self.values[t][i]) ^ u32::from(!l.polarity()))
    }
}
pub(in crate::ic3) fn search(ts: &Transys, stop: impl Fn() -> bool) -> Option<BlCex> {
    // Reserve a longer search for wide state spaces where preprocessing
    // alone can cost more than a short symbolic prefix.
    let last = if ts.latch.len() >= 65_536 { 23 } else { 13 };
    probe(ts, last, stop)
}

fn probe(ts: &Transys, last: usize, stop: impl Fn() -> bool) -> Option<BlCex> {
    if stop() {
        return None;
    }
    let n = ts.latch.len();
    let m = ts.input.len();
    let mut p = Prefix {
        ts,
        next: vec![Lit::NONE; ts.rel.num_var()],
        values: vec![],
        known: vec![],
        circuit: Circuit::new(n + (last + 1) * m),
    };
    // Resolve input guards first. In particular, specializing the clock
    // before evaluating the other constraints can erase an entire phase.
    let mut constraints = ts.constraint().collect::<Vec<_>>();
    constraints.sort_by_key(|c| !ts.rel.dep(c.var()).iter().any(|x| ts.input.contains(x)));
    let mut valid = 1;
    let mut bad = 0;
    for t in 0..=last {
        if stop() {
            return None;
        }
        let mut row = vec![Wire::MAX; ts.rel.num_var()];
        row[0] = 0;
        if t == 0 {
            for (j, v) in ts.latch().enumerate() {
                p.next[usize::from(v)] = ts.next(v.lit());
                row[usize::from(v)] = if let Some(l) = ts.init(v) {
                    u32::from(l.try_constant()?)
                } else {
                    Circuit::leaf(j + 1)
                };
            }
        }
        for (j, v) in ts.input().enumerate() {
            row[usize::from(v)] = Circuit::leaf(n + t * m + j + 1);
        }
        p.values.push(row);
        for &c in &constraints {
            let signal = p.resolve(t, c, 0)?;
            valid = p.circuit.and(valid, signal);
            p.force(signal);
        }
        if valid == 0 {
            break;
        }
        let root = p.resolve(t, ts.bad[0], 0)?;
        // A counterexample can end at t. Constraints after t cannot
        // invalidate an earlier disjunct, even on a dead end.
        let error = p.circuit.and(valid, root);
        bad = p.circuit.or(bad, error);
    }
    if bad == 0 || stop() {
        return None;
    }
    let d = p.circuit;
    let mark = d.cone_mask([bad]);
    // Keep the direct encoding below roughly 400k gate clauses.
    if mark.iter().skip(d.leaves + 1).filter(|&&v| v).count() > 1 << 17 {
        return None;
    }
    let (mut solver, lit) = d.solver(vec![bad]);
    if stop() || !solver.solve_limited(&[lit(bad)], 1200)? || stop() {
        return None;
    }
    let sample =
        |i: usize| u64::from(mark[i] && solver.sat_value(lit(Circuit::leaf(i))).unwrap_or(false));
    let initial = ts
        .latch()
        .enumerate()
        .map(|(j, v)| {
            Some(if let Some(l) = ts.init(v) {
                u64::from(l.try_constant()?)
            } else {
                sample(j + 1)
            })
        })
        .collect::<Option<Vec<_>>>()?;
    let inputs = (0..=last)
        .map(|t| (0..m).map(|j| sample(n + t * m + j + 1)).collect())
        .collect::<Vec<_>>();
    Simulation::new(ts).replay(&initial, &inputs, 1)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_later_dead_end_cannot_invalidate_a_witness() {
        let mut ts = Transys::new();
        let x = ts.new_var();
        ts.add_input(x);
        let q = ts.new_var();
        ts.add_latch(q, Some(Lit::FALSE), Lit::TRUE);
        ts.constraint.push(!q.lit());
        ts.constraint.push(x.lit());
        ts.bad.push(x.lit());
        let trace = probe(&ts, 3, || false).unwrap();
        assert_eq!(trace.len(), 1);
        assert_eq!(trace.replay_complete(&ts, true), Some(0));
        ts.bad[0] = !x.lit();
        assert!(probe(&ts, 3, || false).is_none());
    }

    #[test]
    fn recover_inputs_and_free_reset_across_a_clock_edge() {
        let mut ts = Transys::new();
        let x = ts.new_var();
        ts.add_input(x);
        let q = ts.new_var();
        ts.add_latch(q, Some(Lit::FALSE), x.lit());
        let free = ts.new_var();
        ts.add_latch(free, None, free.lit());
        ts.bad.push(ts.rel.new_and([q.lit(), !x.lit(), free.lit()]));
        assert!(probe(&ts, 0, || false).is_none());
        assert!(probe(&ts, 1, || true).is_none());
        let trace = probe(&ts, 1, || false).unwrap();
        assert_eq!(trace.len(), 2);
        assert_eq!(trace.replay_complete(&ts, true), Some(0));
    }

    #[test]
    fn propagate_clock_constraints_into_next_state() {
        let mut ts = Transys::new();
        let clock = ts.new_var();
        ts.add_input(clock);
        let phase = ts.new_var();
        ts.add_latch(phase, Some(Lit::FALSE), !phase.lit());
        ts.constraint
            .push(ts.rel.new_xnor(phase.lit(), clock.lit()));
        let delayed = ts.new_var();
        ts.add_latch(delayed, Some(Lit::FALSE), clock.lit());
        ts.bad.push(ts.rel.new_and([delayed.lit(), !clock.lit()]));
        assert!(probe(&ts, 1, || false).is_none());
        let trace = probe(&ts, 2, || false).unwrap();
        assert_eq!(trace.len(), 3);
        assert_eq!(trace.replay_complete(&ts, true), Some(0));
        ts.bad[0] = ts.rel.new_and([delayed.lit(), clock.lit()]);
        assert!(probe(&ts, 4, || false).is_none());
    }
}
