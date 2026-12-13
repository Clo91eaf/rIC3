//! Strengthen k-induction with history bits. Each valid stage must be
//! preceded by the previous stage. The history variables are real latches
//! in both the SAT instance and the emitted induction witness.
mod compact;
use crate::{
    BlProof,
    kind::Kind,
    transys::{Transys, TransysIf, pipeline::Pipeline, unroll::TransysUnroll},
};
use cadical::CaDiCaL;
use logicrs::{Lit, LitVec, LitVvec, satif::Satif};

const K: usize = 5;
fn remember(ts: &mut Transys, source: Lit) -> Lit {
    let v = ts.new_var();
    ts.add_latch(v, Some(Lit::FALSE), source);
    v.lit()
}

fn strengthen(ts: &mut Transys, p: &Pipeline) -> Vec<LitVec> {
    let [issue, first, second] = p.stages;
    let mut cubes = vec![LitVec::from([issue, p.seen])];
    for &x in &p.clean {
        if x != p.seen {
            cubes.push(LitVec::from([!p.seen, x]));
        }
    }
    for (a, b) in [(issue, first), (first, second)] {
        cubes.push(LitVec::from([b, !remember(ts, a)]));
    }
    let mut last = LitVec::from_iter(p.guard.iter().copied());
    last.push(!remember(ts, second));
    cubes.push(last);
    cubes
}

fn exclude(s: &mut CaDiCaL, assumptions: &[Lit], stop: &impl Fn() -> bool) -> Option<()> {
    if stop() || s.solve_limited(assumptions, 30_000)? {
        return None;
    }
    s.add_clause(&assumptions.iter().map(|x| !*x).collect::<Vec<_>>());
    Some(())
}

fn check(ts: &Transys, p: &Pipeline, cubes: &[LitVec], stop: &impl Fn() -> bool) -> Option<()> {
    let mut u = TransysUnroll::new(ts);
    u.unroll_to(K);
    let at = |cube: &LitVec, k| cube.iter().map(|&l| u.lit_next(l, k)).collect::<Vec<_>>();
    let solver = || {
        // The repeated bit comparisons share the same large unrolling.
        // Avoid simplifying it again between small assumption queries.
        let mut s = CaDiCaL::without_inprocessing();
        s.new_var_to(u.max_var);
        s.add_clause(&[Lit::TRUE]);
        s
    };
    // Check each initial prefix before loading the next constraint. An
    // error may have no legal continuation.
    let mut base = solver();
    ts.load_init(&mut base);
    for k in 0..K {
        if stop() {
            return None;
        }
        u.load_trans(&mut base, k, true);
        for cube in cubes {
            exclude(&mut base, &at(cube, k), stop)?;
        }
        exclude(&mut base, &[u.lit_next(ts.bad[0], k)], stop)?;
    }
    drop(base);
    log::debug!("pipeline base cases passed");
    let mut s = solver();
    for k in 0..=K {
        if stop() {
            return None;
        }
        u.load_trans(&mut s, k, true);
        if k < K {
            for cube in cubes {
                s.add_clause(&cube.iter().map(|&x| !u.lit_next(x, k)).collect::<Vec<_>>());
            }
        }
    }
    // Only the history invariants are assumed at earlier steps.
    for (i, cube) in cubes.iter().enumerate() {
        if exclude(&mut s, &at(cube, K), stop).is_none() {
            log::debug!("pipeline invariant {i} failed");
            return None;
        }
    }
    log::debug!("pipeline stage induction passed");
    // Check that even the full error predicate implies each proposed
    // guard literal before restricting this last step to the comparison.
    let bad = u.lit_next(ts.bad[0], K);
    for &g in &p.guard {
        let guard = u.lit_next(g, K);
        exclude(&mut s, &[bad, !guard], stop)?;
        s.add_clause(&[guard]);
    }
    let mut outputs: Vec<_> = p
        .reads
        .iter()
        .flat_map(|&(x, y)| [x, y])
        .map(|l| u.lit_next(l, K - 3))
        .collect();
    let split = outputs.len();
    outputs.extend(p.errors.iter().map(|&l| u.lit_next(l, K)));
    outputs.push(bad);
    compact::rebuild(&u, p, cubes, &mut s, &mut outputs, stop)?;
    for pair in outputs[..split].chunks_exact(2) {
        let (a, b) = (pair[0], pair[1]);
        exclude(&mut s, &[a, !b], stop)?;
        exclude(&mut s, &[!a, b], stop)?;
    }
    log::debug!("pipeline operands checked");
    for &e in &outputs[split..] {
        exclude(&mut s, &[e], stop)?;
    }
    Some(())
}

pub(super) fn prove(ts: &Transys, stop: impl Fn() -> bool) -> Option<BlProof> {
    let p = Pipeline::read(ts)?;
    log::debug!(
        "checking pipeline with {} reset bits and {} comparisons",
        p.clean.len(),
        p.errors.len()
    );
    let mut ts = ts.clone();
    let cubes = strengthen(&mut ts, &p);
    check(&ts, &p, &cubes, &stop)?;
    Some(Kind::induction_proof(ts, K, LitVvec::from_iter(cubes), 0))
}

#[cfg(test)]
mod tests {
    use super::*;

    // A single issue may occur arbitrarily late, followed by three
    // one-cycle stages. Its data is copied into two separate registers.
    fn example() -> (Transys, Pipeline) {
        let mut ts = Transys::new();
        let request = ts.new_var();
        ts.add_input(request);
        let data = ts.new_var();
        ts.add_input(data);
        let issue = ts.new_var().lit();
        let seen = ts.new_var().lit();
        let ready = ts.rel.new_and([!seen, !issue]);
        let start = ts.rel.new_and([request.lit(), ready]);
        let sticky = !ts.rel.new_and([!issue, !seen]);
        ts.add_latch(issue.var(), Some(Lit::FALSE), start);
        ts.add_latch(seen.var(), Some(Lit::FALSE), sticky);
        let first = remember(&mut ts, issue);
        let second = remember(&mut ts, first);
        let done = remember(&mut ts, second);
        let left = remember(&mut ts, data.lit());
        let right = remember(&mut ts, data.lit());
        let a = ts.rel.new_and([left, !right]);
        let b = ts.rel.new_and([!left, right]);
        let diff = !ts.rel.new_and([!a, !b]);
        let bad = ts.rel.new_and([done, diff]);
        ts.bad.push(bad);
        let p = Pipeline {
            stages: [issue, first, second],
            seen,
            guard: vec![done],
            errors: vec![bad],
            reads: vec![(left, right)],
            clean: vec![first, second],
        };
        (ts, p)
    }

    #[test]
    fn stage_history_and_operand_guesses_are_checked() {
        let (mut ts, mut p) = example();
        let cubes = strengthen(&mut ts, &p);
        assert!(crate::transys::product::Circuit::read(&ts).is_some());
        assert!(check(&ts, &p, &cubes, &|| false).is_some());
        p.reads[0].1 = !p.reads[0].1;
        assert!(check(&ts, &p, &cubes, &|| false).is_none());
        p.reads.clear();
        let first = p.stages[1];
        ts.next.insert(first.var(), first);
        ts.init.insert(first.var(), Lit::TRUE);
        assert!(check(&ts, &p, &cubes, &|| false).is_none());
    }

    #[test]
    fn a_real_error_survives_comparison_reduction() {
        let (mut ts, mut p) = example();
        let mut delayed = Lit::TRUE;
        for _ in 0..K {
            delayed = remember(&mut ts, delayed);
        }
        // The first K states are safe. At K there is an error even
        // though the guessed operand equality holds.
        ts.bad[0] = ts.rel.new_and([delayed, p.guard[0]]);
        p.errors.clear();
        let cubes = strengthen(&mut ts, &p);
        assert!(check(&ts, &p, &cubes, &|| false).is_none());
    }

    #[test]
    fn an_incorrect_guard_cannot_hide_a_late_error() {
        let (mut ts, mut p) = example();
        let mut delayed = Lit::TRUE;
        for _ in 0..K {
            delayed = remember(&mut ts, delayed);
        }
        ts.bad[0] = delayed;
        p.errors.clear();
        p.reads.clear();
        let cubes = strengthen(&mut ts, &p);
        assert!(check(&ts, &p, &cubes, &|| false).is_none());
    }

    #[test]
    fn check_short_paths_before_loading_later_constraints() {
        let (mut ts, mut p) = example();
        let bit = ts.new_var();
        ts.add_latch(bit, Some(Lit::FALSE), Lit::TRUE);
        ts.constraint.push(!bit.lit());
        ts.bad[0] = !bit.lit();
        p.errors[0] = !bit.lit();
        let cubes = strengthen(&mut ts, &p);
        assert!(check(&ts, &p, &cubes, &|| false).is_none());
    }
}
