//! Controllers with different internal schedules may agree again after
//! several steps. Guess a set of synchronization points, then prove a
//! bounded return to that set from every point, checking safety in between.
use super::{Builder, functional, get};
use crate::{
    BlProof,
    ic3::IC3,
    transys::{Transys, TransysIf, unroll::TransysUnroll},
};
use giputils::hash::GHashMap;
use logicrs::{DagCnf, Lit, Var, satif::Satif};

fn candidates(ts: &Transys) -> Option<(Transys, [Lit; 3])> {
    let bad = ts.bad[0];
    let cone = ts.rel.fanins([bad.var()]);
    if ts.input().any(|v| cone.contains(&v)) {
        return None;
    }
    let mut init = vec![];
    let mut done = vec![!bad];
    for v in ts.latch() {
        if let Some(value) = ts.init(v) {
            let l = v.lit().not_if(!value.try_constant()?);
            init.push(l);
            if cone.contains(&v) {
                done.push(!l);
            }
        }
    }
    if done.len() < 3 {
        return None;
    }
    let mut aug = ts.clone();
    let reset = aug.rel.new_and(init);
    let finished = aug.rel.new_and(done);

    // Simplify the first transition under reset. Equal next expressions
    // suggest which registers capture the same data at the start of a round.
    let mut out = DagCnf::new();
    let mut m = vec![Lit::FALSE; ts.rel.num_var()];
    for v in ts.input().chain(ts.latch()) {
        m[usize::from(v)] = ts.init(v).unwrap_or_else(|| out.new_var().lit());
    }
    let gates: Vec<_> = ts
        .rel
        .iter()
        .skip(1)
        .filter_map(|(v, c)| (!c.is_empty()).then_some(v))
        .collect();
    Builder::default().eval(&ts.rel, &mut out, &mut m, &gates)?;
    let image = |v: Var| get(&m, ts.next(v.lit()));
    let selector = ts
        .latch()
        .filter(|&v| ts.init(v).is_some())
        .map(image)
        .find(|x| !x.var().is_constant())?
        .var();
    let mut classes = GHashMap::default();
    let mut launch = vec![];
    for v in ts.latch() {
        let x = image(v);
        if x.var() == selector {
            launch.push(v.lit().not_if(x.polarity()));
        } else if let Some(value) = x.try_constant() {
            launch.push(v.lit().not_if(!value));
        } else if let Some(&other) = classes.get(&x.var()) {
            launch.push(aug.rel.new_xnor(v.lit().not_if(!x.polarity()), other));
        } else {
            classes.insert(x.var(), v.lit().not_if(!x.polarity()));
        }
    }
    let launch = aug.rel.new_and(launch);
    Some((aug, [reset, finished, launch]))
}

fn prove(ts: &Transys, stop: impl Fn() -> bool) -> Option<BlProof> {
    if !ts.constraint.is_empty() || !functional(ts) || stop() {
        return None;
    }
    let (aug, points) = candidates(ts)?;
    returns(aug.clone(), &points, 8, &stop).or_else(|| {
        // If the controllers advance at different rates, even their
        // launch states can lose alignment. On small cones try a longer
        // interval from reset to completion without the launch predicate.
        if ts.rel.num_var() > 512 || stop() {
            return None;
        }
        returns(aug, &points[..2], 64, &stop)
    })
}

fn returns(
    mut aug: Transys,
    points: &[Lit],
    limit: usize,
    stop: &impl Fn() -> bool,
) -> Option<BlProof> {
    let cut = aug.rel.new_or(points.iter().copied());
    let mut u = TransysUnroll::new(&aug);
    u.unroll_to(limit);
    let mut bound = 1;
    for &point in points {
        let mut sat = cadical::CaDiCaL::new();
        sat.new_var();
        sat.add_clause(&[Lit::TRUE]);
        for k in 0..=limit {
            if stop() {
                return None;
            }
            u.load_trans(&mut sat, k, true);
            if k == 0 {
                sat.add_clause(&[point]);
            }
            if sat.solve_limited(&[u.lit_next(aug.bad[0], k)], 50_000)? {
                return None;
            }
            if k == 0 {
                continue;
            }
            let outside = !u.lit_next(cut, k);
            if !sat.solve_limited(&[outside], 200_000)? {
                bound = bound.max(k);
                break;
            }
            if k == limit {
                return None;
            }
            // A path which has already returned restarts at one of the
            // checked points. Only the other paths need a longer prefix.
            sat.add_clause(&[outside]);
        }
    }
    history(&aug, cut, bound)
}

// The augmented invariant says the current state is at a cut, or the
// sampled suffix is a legal path from one within the last bound-1 steps.
// The oldest cut can fall out only when another cut has been reached.
fn history(ts: &Transys, cut: Lit, bound: usize) -> Option<BlProof> {
    let mut proof = ts.clone();
    let mut cases = vec![cut];
    let gates: Vec<_> = ts
        .rel
        .iter()
        .skip(1)
        .filter_map(|(v, c)| (!c.is_empty()).then_some(v))
        .collect();
    let mut recent = vec![Lit::FALSE; ts.rel.num_var()];
    for v in ts.latch().chain(ts.input()) {
        recent[usize::from(v)] = v.lit();
    }
    let mut builder = Builder::default();
    let mut chain = Lit::TRUE;
    for _ in 1..bound {
        let mut older = vec![Lit::FALSE; ts.rel.num_var()];
        for v in ts.latch().chain(ts.input()) {
            let q = proof.new_var();
            proof.add_latch(q, None, recent[usize::from(v)]);
            older[usize::from(v)] = q.lit();
        }
        builder.eval(&ts.rel, &mut proof.rel, &mut older, &gates)?;
        let mut edges = vec![chain];
        for v in ts.latch() {
            edges.push(
                proof
                    .rel
                    .new_xnor(recent[usize::from(v)], get(&older, ts.next(v.lit()))),
            );
        }
        chain = proof.rel.new_and(edges);
        cases.push(proof.rel.new_and([chain, get(&older, cut)]));
        recent = older;
    }
    let inv = proof.rel.new_or(cases);
    proof.bad[0] = proof.rel.new_or([ts.bad[0], !inv]);
    Some(BlProof::new(proof))
}

impl IC3 {
    pub(in crate::ic3) fn cut_proof(&self) -> Option<BlProof> {
        let ts = &self.ots;
        if !self.cfg.adaptive
            || !(32..=512).contains(&ts.latch.len())
            || !(4..=64).contains(&ts.init.len())
            || ts.init.len() * 3 > ts.latch.len()
            || ts.rel.num_var() > 8192
            // If a ready flag permanently exits reset, returning to the
            // initial state is impossible. Leave these controllers to the
            // phase-based search without first paying for an unrolling.
            || ts.init.iter().any(|(&v, &init)| {
                init.try_constant().is_some() && ts.next(v.lit()) == !init
            })
            || self.is_interrupted()
        {
            return None;
        }
        prove(ts, || self.is_interrupted())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sampled_suffix_is_inductive_and_a_corrupt_output_fails() {
        check_suffix(3);
        check_suffix(10);
    }

    fn check_suffix(latency: usize) {
        let mut ts = Transys::new();
        let reset = ts.new_var();
        let data = ts.new_var();
        ts.add_input(reset);
        ts.add_input(data);
        let idle = ts.new_var();
        ts.add_latch(idle, Some(Lit::TRUE), reset.lit());
        let mut last = idle.lit();
        for _ in 0..latency {
            let q = ts.new_var();
            let next = ts.rel.new_and([last, !reset.lit()]);
            ts.add_latch(q, Some(Lit::FALSE), next);
            last = q.lit();
        }
        let mut flags = vec![];
        for _ in 0..2 {
            let v = ts.new_var();
            let set = ts.rel.new_or([last, v.lit()]);
            let next = ts.rel.new_and([set, !reset.lit()]);
            ts.add_latch(v, Some(Lit::FALSE), next);
            flags.push(v.lit());
        }
        let x = ts.new_var();
        let y = ts.new_var();
        for v in [x, y] {
            let load = ts.rel.new_and([idle.lit(), data.lit()]);
            let hold = ts.rel.new_and([!idle.lit(), v.lit()]);
            let next = ts.rel.new_or([load, hold]);
            ts.add_latch(v, None, next);
        }
        flags.push(ts.rel.new_xor(x.lit(), y.lit()));
        ts.bad.push(ts.rel.new_and(flags));
        assert!(prove(&ts, || true).is_none());
        let proof = prove(&ts, || false).unwrap();
        assert!(proof.latch.len() > ts.latch.len());
        let mut u = TransysUnroll::new(&proof.proof);
        u.unroll();
        let mut s = cadical::CaDiCaL::new();
        s.new_var();
        s.add_clause(&[Lit::TRUE]);
        u.load_trans(&mut s, 0, true);
        u.load_trans(&mut s, 1, true);
        let bad = proof.bad[0];
        assert!(!s.solve(&[!bad, u.lit_next(bad, 1)]));
        proof.load_init(&mut s);
        assert!(!s.solve(&[bad]));
        ts.next.insert(y, !data.lit());
        assert!(prove(&ts, || false).is_none());
    }
}
