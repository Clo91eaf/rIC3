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

// Restrict the fixed-depth query to gates feeding a comparison, the
// complete bad predicate, an initial clause or any prefix constraint.
// Removing other clauses can only weaken this UNSAT query.
fn prove_at(ts: &Transys, depth: usize, pairs: &[(Lit, Lit)], stop: impl Fn() -> bool) -> bool {
    let mut u = TransysUnroll::new(ts);
    u.unroll_to(depth);
    let id = |l: Lit| usize::from(l.var());
    let mut needed = vec![false; usize::from(u.max_var) + 1];
    needed[0] = true;
    let init = ts.inits();
    for clause in &init {
        for &l in clause {
            needed[id(l)] = true;
        }
    }
    let bad = u.lit_next(ts.bad[0], depth);
    needed[id(bad)] = true;
    for &(a, b) in pairs {
        needed[id(u.lit_next(a, depth))] = true;
        needed[id(u.lit_next(b, depth))] = true;
    }
    // Work backwards through the unrolling. A latch already maps to
    // its previous driver, including when its polarity has changed.
    for k in (0..=depth).rev() {
        if stop() {
            return false;
        }
        for l in ts.constraint() {
            needed[id(u.lit_next(l, k))] = true;
        }
        for (v, _) in ts.rel.iter().rev() {
            if needed[id(u.lit_next(v.lit(), k))] {
                for &d in ts.rel.dep(v) {
                    needed[id(u.lit_next(d.lit(), k))] = true;
                }
            }
        }
    }
    // Keep the original variable order among the surviving gates.
    let mut s = cadical::CaDiCaL::new();
    let map: Vec<_> = needed
        .iter()
        .map(|&use_it| use_it.then(|| s.new_var().lit()))
        .collect();
    s.add_clause(&[Lit::TRUE]);
    let remap = |x: Lit| {
        map[id(x)]
            .expect("unmarked comparison fanin")
            .not_if(!x.polarity())
    };
    log::debug!(
        "guarded window reduced from {} to {} variables",
        needed.len(),
        s.num_var()
    );
    let mut clause = vec![];
    for k in 0..=depth {
        if stop() {
            return false;
        }
        for (v, cs) in ts.rel.iter().skip(1) {
            if !needed[id(u.lit_next(v.lit(), k))] {
                continue;
            }
            for c in cs {
                clause.clear();
                clause.extend(c.iter().map(|&l| remap(u.lit_next(l, k))));
                s.add_clause(&clause);
            }
        }
    }
    for k in 0..=depth {
        for c in ts.constraint() {
            s.add_clause(&[remap(u.lit_next(c, k))]);
        }
    }
    for c in init {
        clause.clear();
        clause.extend(c.iter().copied().map(remap));
        s.add_clause(&clause);
    }
    s.add_clause(&[remap(bad)]);
    for &(x, y) in pairs {
        let (a, b) = (remap(u.lit_next(x, depth)), remap(u.lit_next(y, depth)));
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
    fn retain_symbolic_initial_values_and_prefix_constraints() {
        let mut ts = Transys::new();
        let a = ts.new_var();
        let b = ts.new_var();
        ts.add_input(a);
        ts.add_input(b);
        let x = ts.new_var();
        let y = ts.new_var();
        let both = ts.rel.new_and([a.lit(), b.lit()]);
        let either = ts.rel.new_or([a.lit(), b.lit()]);
        ts.add_latch(x, Some(!both), !x.lit());
        ts.add_latch(y, Some(Lit::FALSE), !either);
        ts.constraint.push(!either);
        // The first latch starts high and toggles. The second samples
        // the previous input, which is forced low in that frame.
        ts.bad.push(ts.rel.new_or([x.lit(), !y.lit()]));
        let pairs = [(x.lit(), !y.lit())];
        assert!(prove_at(&ts, 1, &pairs, || false));
        assert!(!prove_at(&ts, 2, &pairs, || false));
        ts.constraint.clear();
        assert!(!prove_at(&ts, 1, &pairs, || false));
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
