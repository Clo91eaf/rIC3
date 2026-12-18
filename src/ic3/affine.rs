//! Compress long counterexamples as runs of words with constant per-step
//! increments. Samples only propose a run. A separate symbolic check
//! rules out every earlier mismatch before jumping to the next state.
use super::{IC3, guided};
use crate::{
    tracer::InputSequence,
    transys::{Transys, TransysIf},
};
use cadical::CaDiCaL;
use logicrs::{Lit, Var, satif::Satif};
use std::collections::HashMap;

pub(super) struct Path {
    initial: Vec<Lit>,
    inputs: usize,
    runs: Vec<Run>,
}

impl Path {
    pub(super) fn depth(&self) -> usize {
        self.runs.iter().map(|r| r.n as usize).sum::<usize>() - 1
    }
}

impl InputSequence for Path {
    fn initial(&self) -> &[Lit] {
        &self.initial
    }
    fn visit(&self, emit: &mut dyn FnMut(&[bool])) {
        let mut row = vec![false; self.inputs];
        for run in &self.runs {
            for t in 0..run.n {
                for ((bits, &x), &step) in row.chunks_mut(32).zip(&run.input).zip(&run.di) {
                    let word = x.wrapping_add(step.wrapping_mul(t));
                    for (j, bit) in bits.iter_mut().rev().enumerate() {
                        *bit = word >> j & 1 != 0;
                    }
                }
                emit(&row);
            }
        }
    }
}

impl IC3 {
    pub(super) fn affine_trace(&self) -> Option<Path> {
        let ts = &self.ots;
        if !self.cfg.adaptive
            || !ts.constraint.is_empty()
            || ts.bad.len() != 1
            || !(64..=256).contains(&ts.latch.len())
            || ts.input.len() < ts.latch.len()
            || ts.rel.num_var() > 4096
            || ts.init.len() > 8
            || !self.tracer.accepts_sequence()
        {
            return None;
        }
        let valid = guided::validity_bit(ts)?;
        let runs = run(ts, valid, || self.is_interrupted())?;
        let (state, _) = vars(ts);
        let initial = assign(&state, &runs[0].state);
        Some(Path {
            initial,
            inputs: ts.input.len(),
            runs,
        })
    }
}
const BITS: usize = 25;

struct Run {
    state: Vec<u32>,
    input: Vec<u32>,
    ds: Vec<u32>,
    di: Vec<u32>,
    n: u32,
}
// Propose a control prefix followed by big-endian 32-bit words.
// Even a wrong partition must pass every clause of the original relation.
fn vars(ts: &Transys) -> (Vec<Vec<Var>>, Vec<Vec<Var>>) {
    let p = ts.latch.len() % 32;
    let mut state = vec![ts.latch[..p].to_vec()];
    state.extend(ts.latch[p..].chunks(32).map(|a| a.to_vec()));
    (state, ts.input.chunks(32).map(|a| a.to_vec()).collect())
}
fn read(s: &CaDiCaL, words: &[Vec<Var>], f: impl Fn(Lit) -> Lit) -> Vec<u32> {
    words
        .iter()
        .map(|word| {
            word.iter().fold(0u32, |x, v| {
                (x << 1) | {
                    let l = f(v.lit());
                    s.sat_value(l).unwrap_or(!l.polarity()) as u32
                }
            })
        })
        .collect()
}
fn assign(words: &[Vec<Var>], val: &[u32]) -> Vec<Lit> {
    words
        .iter()
        .zip(val)
        .flat_map(|(w, &n)| {
            w.iter()
                .enumerate()
                .map(move |(j, v)| v.lit().not_if((n >> (w.len() - 1 - j)) & 1 == 0))
        })
        .collect()
}
fn advance(x: &[u32], d: &[u32], t: u32) -> Vec<u32> {
    x.iter()
        .zip(d)
        .map(|(&v, &a)| v.wrapping_add(a.wrapping_mul(t)))
        .collect()
}
fn delta(a: &[u32], b: &[u32]) -> Option<Vec<u32>> {
    a.iter()
        .zip(b)
        .map(|(&x, &y)| {
            let d = y.wrapping_sub(x);
            (d <= 1 || d == u32::MAX).then_some(d)
        })
        .collect()
}
// A unit slope uses ripple carry or ripple borrow, truncated to width n.
fn sum(ts: &mut Transys, time: &[Lit], x: u32, d: u32, n: usize) -> Vec<Lit> {
    let mut carry = Lit::FALSE;
    (0..n)
        .map(|j| {
            let b = (x >> j) & 1 != 0;
            if d == 0 {
                return Lit::constant(b);
            }
            let t = time.get(j).copied().unwrap_or(Lit::FALSE);
            let z = ts.rel.new_xor(t, carry).not_if(b);
            carry = if b == (d == 1) {
                ts.rel.new_or([t, carry])
            } else {
                ts.rel.new_and([t, carry])
            };
            z
        })
        .collect()
}
// Build an explicit assignment for every internal gate. A missing
// transition at some offset must appear as a violated clause, since
// simply assuming the transition relation could hide a dead end.
fn verify(ts: &Transys, run: &Run, stop: &impl Fn() -> bool) -> Option<u32> {
    let (state, input) = vars(ts);
    let mut q = Transys::new();
    let time: Vec<_> = (0..BITS).map(|_| q.new_var().lit()).collect();
    let mut cache = HashMap::new();
    let mut sum = |q: &mut Transys, time: &[Lit], x: u32, d: u32, n: usize| {
        cache
            .entry((x, d, n))
            .or_insert_with(|| sum(q, time, x, d, n))
            .clone()
    };
    let mut map = vec![Lit::FALSE; ts.rel.num_var()];
    for ((w, &x), &d) in state
        .iter()
        .zip(&run.state)
        .zip(&run.ds)
        .chain(input.iter().zip(&run.input).zip(&run.di))
    {
        for (v, l) in w.iter().rev().zip(sum(&mut q, &time, x, d, w.len())) {
            map[usize::from(*v)] = l;
        }
    }
    let at = |map: &[Lit], l: Lit| map[usize::from(l.var())].not_if(!l.polarity());
    let mut fail = vec![];
    for (v, cs) in ts.rel.iter().skip(1) {
        if cs.is_empty() {
            continue;
        }
        if ts.latch.contains(&v) || ts.input.contains(&v) {
            return None;
        }
        let mut terms = vec![];
        for c in cs {
            let (&out, args) = c.as_slice().split_last()?;
            if out.var() != v || args.iter().any(|l| l.var() >= v) {
                return None;
            }
            if out.polarity() {
                terms.push(q.rel.new_and(args.iter().map(|&l| !at(&map, l))));
            }
        }
        map[usize::from(v)] = q.rel.new_or(terms);
        for c in cs {
            fail.push(!q.rel.new_or(c.iter().map(|&l| at(&map, l))));
        }
    }
    fail.push(at(&map, ts.bad[0]));
    for ((w, &x), &d) in state.iter().zip(&run.state).zip(&run.ds) {
        for (v, l) in w
            .iter()
            .rev()
            .zip(sum(&mut q, &time, x.wrapping_add(d), d, w.len()))
        {
            fail.push(q.rel.new_xor(at(&map, ts.next(v.lit())), l));
        }
    }
    let mismatch = q.rel.new_or(fail);
    let mut s = CaDiCaL::new();
    q.load_trans(&mut s, true);
    s.add_clause(&[mismatch]);
    if !s.solve_limited(&[], 5000)? {
        return Some(1 << BITS);
    }
    // Find the least unsigned offset with a mismatch, keeping the
    // prefix satisfiable at every bit. The endpoint is excluded.
    let mut m = 0;
    for &l in time.iter().rev() {
        if stop() {
            return None;
        }
        m <<= 1;
        if s.solve_limited(&[!l], 5000)? {
            s.add_clause(&[!l]);
        } else {
            s.add_clause(&[l]);
            m |= 1;
        }
    }
    Some(m)
}
fn run(ts: &Transys, valid: Lit, stop: impl Fn() -> bool) -> Option<Vec<Run>> {
    let (state, input) = vars(ts);
    let mut s = CaDiCaL::new();
    ts.load_trans(&mut s, true);
    let mut path = vec![];
    let mut cur = vec![];
    for v in ts.latch() {
        if let Some(init) = ts.init(v) {
            cur.push(v.lit().not_if(!init.try_constant()?));
        }
    }
    for _ in 0..16 {
        if stop() {
            return None;
        }
        cur.push(ts.bad[0]);
        let bad = s.solve_limited(&cur, 1000)?;
        if !bad {
            cur.pop();
            cur.push(valid);
            if !s.solve_limited(&cur, 1000)? {
                return None;
            }
        }
        let x = read(&s, &state, |l| l);
        let a = read(&s, &input, |l| l);
        let mut run = Run {
            ds: vec![0; x.len()],
            di: vec![0; a.len()],
            state: x,
            input: a,
            n: 1,
        };
        if bad {
            path.push(run);
            return Some(path);
        }
        let y = read(&s, &state, |l| ts.next(l));
        cur = assign(&state, &y);
        let mut again = cur.clone();
        again.push(valid);
        if let Some(ds) = delta(&run.state, &y)
            && ds.iter().any(|&d| d != 0)
            && s.solve_limited(&again, 1000)?
            && let Some(di) = delta(&run.input, &read(&s, &input, |l| l))
        {
            run.ds = ds;
            run.di = di;
            if let Some(n) = verify(ts, &run, &stop)
                && n > 1
            {
                run.n = n;
                cur = assign(&state, &advance(&run.state, &run.ds, n));
            }
        }

        path.push(run);
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    // A 32-bit counter. The input is forced to follow the counter
    // on the proposed run, so replay exercises the input bit order.
    fn counter(start: u32, target: u32, down: bool) -> (Transys, Lit) {
        let mut ts = Transys::new();
        let mut valid = vec![];
        let mut bad = vec![];
        let mut regs = vec![];
        for _ in 0..32 {
            let i = ts.new_var();
            ts.add_input(i);
            regs.push(ts.new_var());
        }
        let mut carry = Lit::TRUE;
        let mut next = vec![];
        for (j, (&v, &i)) in regs.iter().zip(&ts.input).rev().enumerate() {
            valid.push(!ts.rel.new_xor(v.lit(), i.lit()));
            bad.push(v.lit().not_if((target >> j) & 1 == 0));
            next.push(ts.rel.new_xor(v.lit(), carry));
            carry = ts.rel.new_and([v.lit().not_if(down), carry]);
        }
        for (j, (v, n)) in regs.into_iter().zip(next.into_iter().rev()).enumerate() {
            ts.add_latch(v, Some(Lit::constant((start >> (31 - j)) & 1 != 0)), n);
        }
        ts.bad.push(ts.rel.new_and(bad));
        let valid = ts.rel.new_and(valid);
        (ts, valid)
    }

    #[test]
    fn stop_at_first_bad_across_wrap_in_both_directions() {
        for down in [false, true] {
            let (start, target) = if down {
                (3, u32::MAX - 123)
            } else {
                (u32::MAX - 123, 3)
            };
            let (ts, valid) = counter(start, target, down);
            assert!(run(&ts, valid, || true).is_none());
            let runs = run(&ts, valid, || false).unwrap();
            assert_eq!(runs.len(), 2);
            assert_eq!(runs[0].n, 127);
            assert_eq!(runs[1].state[1], target);
            let initial = assign(&vars(&ts).0, &runs[0].state);
            assert!(initial.iter().map(|l| l.var()).eq(ts.latch()));
            let path = Path {
                initial,
                inputs: 32,
                runs,
            };
            let mut values = vec![];
            path.visit(&mut |row| values.push(row.iter().fold(0u32, |n, &b| 2 * n + u32::from(b))));
            assert_eq!(values.len(), 128);
            assert_eq!(path.depth(), values.len() - 1);
            for (j, &v) in values[..127].iter().enumerate() {
                assert_eq!(
                    v,
                    if down {
                        start.wrapping_sub(j as u32)
                    } else {
                        start.wrapping_add(j as u32)
                    }
                );
            }
        }
    }

    #[test]
    fn reject_wrong_slope_and_unreached_target() {
        let (ts, valid) = counter(3, 999, false);
        let mut runs = run(&ts, valid, || false).unwrap();
        runs[0].ds[1] = u32::MAX;
        assert_eq!(verify(&ts, &runs[0], &|| false), Some(0));
        let (ts, valid) = counter(3, u32::MAX, false);
        assert!(run(&ts, valid, || false).is_none());
    }
}
