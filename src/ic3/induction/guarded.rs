//! Discharge a wide equality observed in a single time window.
//! The guard bounds the possible times. Pairing bits only selects SAT
//! assumptions, so a misidentified comparison cannot establish safety.
use super::{Lit, Satif, TransysIf, TransysUnroll};
use crate::transys::Transys;

fn guard(ts: &Transys) -> Option<Lit> {
    let bad = ts.bad[0];
    ts.rel[bad.var()].iter().find_map(|c| {
        let [g, out] = c.as_slice() else { return None };
        if *out != !bad {
            return None;
        }
        let cone = ts.rel.fanins([g.var()]);
        let count = ts.latch().filter(|x| cone.contains(x)).count();
        ((2..=12).contains(&count) && cone.len() < 64 && !ts.input().any(|x| cone.contains(&x)))
            .then_some(*g)
    })
}

// Prove that from an arbitrary state the guard cannot hold at step k.
// This excludes every longer suffix. From reset allow only one earlier
// step at which the guard might hold. Omit constraints and unrelated
// state in both queries, which can only add possible executions.
fn window(ts: &Transys, g: Lit, stop: impl Fn() -> bool) -> Option<(usize, usize)> {
    let support = ts.rel.fanins([g.var()]);
    let mut init = vec![];
    let mut roots = vec![g.var()];
    for v in ts.latch().filter(|v| support.contains(v)) {
        init.push(v.lit().not_if(!ts.init(v)?.try_constant()?));
        roots.push(ts.next(v.lit()).var());
    }
    let gates = ts.rel.fanins(roots);
    if gates.len() > 256 {
        return None;
    }
    let mut u = TransysUnroll::new(ts);
    let mut s = cadical::CaDiCaL::new();
    s.new_var();
    s.add_clause(&[Lit::TRUE]);
    let mut target = None;
    for k in 0..=32 {
        if stop() {
            return None;
        }
        u.unroll_to(k);
        s.new_var_to(u.max_var);
        for &v in gates.iter() {
            for c in &ts.rel[v] {
                let clause: Vec<_> = c.iter().map(|&x| u.lit_next(x, k)).collect();
                s.add_clause(&clause);
            }
        }
        let goal = u.lit_next(g, k);
        if !s.solve_limited(&[goal], 2000)? {
            return Some((target?, k));
        }
        init.push(goal);
        if s.solve_limited(&init, 2000)? && target.replace(k).is_some() {
            return None;
        }
        init.pop();
    }
    None
}

// Look for a chain of equality tests on a word. Each link has
// a latch, a data expression and optionally the remaining comparisons.
fn pairs(ts: &Transys, g: Lit) -> Option<Vec<(Lit, Lit)>> {
    let mut stack: Vec<_> = ts
        .rel
        .dep(ts.bad[0].var())
        .iter()
        .copied()
        .filter(|&v| v != g.var())
        .collect();
    let mut pairs = vec![];
    while let Some(v) = stack.pop() {
        let d = ts.rel.dep(v);
        if !(2..=3).contains(&d.len()) || pairs.len() >= 64 {
            return None;
        }
        let &x = d.iter().find(|&&x| ts.is_latch(x))?;
        let mut rest = d.iter().copied().filter(|&l| l != x);
        let first = rest.next()?;
        let y = if let Some(last) = rest.next() {
            stack.push(first);
            last
        } else {
            first
        };
        pairs.push((x.lit(), y.lit()));
    }
    (pairs.len() >= 12).then_some(pairs)
}

pub(super) fn prove(ts: &Transys, stop: impl Fn() -> bool) -> Option<usize> {
    if ts.bad.len() != 1
        || ts.bad[0].var().is_constant()
        || ts.constraint.is_empty()
        || ts.rel.num_var() > 24000
    {
        return None;
    }
    let g = guard(ts)?;
    let pairs = pairs(ts, g)?;
    let (depth, k) = window(ts, g, &stop)?;
    log::debug!(
        "checking {} bit pairs at step {depth}, guard excluded after {} steps",
        pairs.len(),
        k
    );
    prove_at(ts, depth, &pairs, stop).then_some(k)
}

fn prove_at(ts: &Transys, depth: usize, pairs: &[(Lit, Lit)], stop: impl Fn() -> bool) -> bool {
    let mut u = TransysUnroll::new(ts);
    u.unroll_to(depth);
    let mut s = cadical::CaDiCaL::new();
    ts.load_init(&mut s);
    for j in 0..=depth {
        if stop() {
            return false;
        }
        u.load_trans(&mut s, j, true);
    }
    s.add_clause(&[u.lit_next(ts.bad[0], depth)]);
    for &(x, y) in pairs {
        let (a, b) = (u.lit_next(x, depth), u.lit_next(y, depth));
        for test in [[!a, b], [a, !b]] {
            if stop() || s.solve_limited(&test, 120000) != Some(false) {
                return false;
            }
            s.add_clause(&[!test[0], !test[1]]);
        }
    }
    // Verify the whole query, including any bits absent from the chain.
    !stop() && s.solve_limited(&[], 8000) == Some(false)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unique_window_and_repeating_guard() {
        let mut ts = Transys::new();
        let lo = ts.new_var();
        let hi = ts.new_var();
        let high = ts.rel.new_or([hi.lit(), lo.lit()]);
        let low = ts.rel.new_or([hi.lit(), !lo.lit()]);
        ts.add_latch(lo, Some(Lit::FALSE), low);
        ts.add_latch(hi, Some(Lit::FALSE), high);
        let g = ts.rel.new_and([hi.lit(), !lo.lit()]);
        let input = ts.new_var();
        ts.add_input(input);
        ts.bad.push(ts.rel.new_and([input.lit(), g]));
        assert_eq!(guard(&ts), Some(g));
        assert_eq!(window(&ts, g, || false), Some((2, 3)));
        assert_eq!(window(&ts, g, || true), None);
        assert_eq!(window(&ts, !g, || false), None);
        ts.next.insert(lo, !lo.lit());
        assert_eq!(window(&ts, g, || false), None);
    }

    #[test]
    fn bit_splits_cannot_hide_an_error_elsewhere() {
        let mut ts = Transys::new();
        let a = ts.new_var();
        let b = ts.new_var();
        ts.add_latch(a, Some(Lit::FALSE), a.lit());
        ts.add_latch(b, Some(Lit::FALSE), b.lit());
        let pairs = [(a.lit(), b.lit())];
        ts.bad.push(ts.rel.new_xor(a.lit(), b.lit()));
        assert!(prove_at(&ts, 1, &pairs, || false));
        assert!(!prove_at(&ts, 1, &pairs, || true));
        ts.next.insert(b, Lit::TRUE);
        assert!(!prove_at(&ts, 1, &pairs, || false));
        ts.next.insert(b, b.lit());
        ts.bad[0] = !a.lit();
        assert!(!prove_at(&ts, 1, &pairs, || false));
    }
}
