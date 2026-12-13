//! Prove modular loop properties using SAT closure over guarded word equalities.
mod guarded;
use crate::transys::{Transys, TransysIf, product::find_product_comparison};
use logicrs::{Lit, satif::Satif};

fn constant(t: &mut Transys, x: &[Lit], c: u64) -> Lit {
    t.rel.new_and(
        x.iter()
            .rev()
            .enumerate()
            .map(|(i, &l)| l.not_if((c >> i) & 1 == 0)),
    )
}

fn eq(t: &mut Transys, x: &[Lit], y: &[Lit]) -> Lit {
    let v = x
        .iter()
        .zip(y)
        .map(|(&a, &b)| !t.rel.new_xor(a, b))
        .collect::<Vec<_>>();
    t.rel.new_and(v)
}

// Always check the whole state set suggested by a template. For each
// control location the candidates are the reset assignment (x=y=1),
// the first update (y=sign_extend(z), x=y+1), and the entire location.
// The first two make the recovered difference vanish in the word ring.
// Locations and successor choices are learned from concrete SAT models.
struct Cover {
    terms: Vec<Lit>,
    base: Lit,
    step: Lit,
}

fn predicates(t: &mut Transys, l: &[Lit], (a, b, d): (usize, usize, usize)) -> Cover {
    let n = (l.len() - 2) % 32 + 2;
    let pc = &l[2..n];
    let ctr = &l[n..n + 32];
    let z = &l[d..d + 32];
    let y = &l[b..b + 64];
    let x = &l[a..a + 64];
    let start = constant(t, x, 1);
    let init = constant(t, y, 1);
    let base = t.rel.new_and([start, init]);
    let mut ext = vec![z[0]; 32];
    ext.extend(z);
    let mut inc = vec![];
    let mut carry = Lit::TRUE;
    for &v in ext.iter().rev() {
        inc.push(t.rel.new_xor(v, carry));
        carry = t.rel.new_and([v, carry]);
    }
    inc.reverse();
    let q = eq(t, y, &ext);
    let r = eq(t, x, &inc);
    let step = t.rel.new_and([q, r]);
    let zero = constant(t, ctr, 0);
    let one = constant(t, ctr, 1);
    let b = t.rel.new_and([base, zero]);
    let s = t.rel.new_and([step, one]);
    let mut terms = vec![!l[0]];
    for k in 0..1 << pc.len() {
        let at = constant(t, pc, k);
        let location = t.rel.new_and([l[0], l[1], at]);
        terms.push(t.rel.new_and([location, b]));
        terms.push(t.rel.new_and([location, s]));
        terms.push(location);
    }
    Cover { terms, base, step }
}

fn find(t: &mut Transys, stop: impl Fn() -> bool) -> Option<Lit> {
    let (arith, a, b, d) = find_product_comparison(t, &stop)?;
    let l: Vec<_> = t.latch().map(|v| v.lit()).collect();
    let next: Vec<_> = l.iter().map(|&x| t.next(x)).collect();
    let now = predicates(t, &l, (a, b, d));
    let after = predicates(t, &next, (a, b, d));
    // Enumerate an overapproximation of the reachable states. A new
    // successor must be covered by at least one as yet unselected term.
    let mut init = cadical::CaDiCaL::new();
    t.load_trans(&mut init, true);
    t.load_init(&mut init);
    let mut s = cadical::CaDiCaL::new();
    t.load_trans(&mut s, true);
    // These two implications follow from the exact polynomial check.
    // All other induction obligations are discharged on the original DAG.
    s.add_clause(&[!now.base, arith]);
    s.add_clause(&[!now.step, arith]);
    let mut pending: Vec<usize> = vec![];
    let mut done = vec![];
    let select = |slv: &cadical::CaDiCaL, cover: &Cover| {
        cover
            .terms
            .iter()
            .position(|&x| slv.sat_value(x) == Some(true))
    };
    while init.solve_limited(
        &pending.iter().map(|&i| !now.terms[i]).collect::<Vec<_>>(),
        2000,
    )? {
        let id = select(&init, &now)?;
        if pending.contains(&id) {
            return None;
        }
        pending.push(id);
    }
    while let Some(&i) = pending.get(done.len()) {
        if stop() {
            return None;
        }
        done.push(i);
        if s.solve_limited(&[now.terms[i], t.bad[0]], 4000)? {
            return None;
        }
        loop {
            let mut assump = vec![now.terms[i]];
            assump.extend(pending.iter().map(|&j| !after.terms[j]));
            if !s.solve_limited(&assump, 10000)? {
                break;
            }
            let j = select(&s, &after)?;
            if pending.contains(&j) {
                return None;
            }
            pending.push(j);
        }
    }

    Some(t.rel.new_or(done.iter().map(|&i| now.terms[i])))
}

impl crate::ic3::IC3 {
    pub(in crate::ic3) fn product_proof(&self) -> Option<crate::BlProof> {
        let ts = &self.ots;
        if self.cfg.adaptive
            && ts.bad.len() == 1
            && !ts.constraint.is_empty()
            && ts.input.len() <= 128
            && (8192..=100000).contains(&ts.rel.num_var())
            && !self.is_interrupted()
        {
            if (226..=240).contains(&ts.latch.len()) {
                let mut proof = ts.clone();
                let inv = guarded::close(&mut proof, || self.is_interrupted())?;
                proof.bad[0] = proof.rel.new_or([!inv, ts.bad[0]]);
                return Some(crate::BlProof::new(proof));
            }
            let layout = crate::transys::product::shift_tests(ts)?;
            // Both products commute. Try both choices of the shifted word
            // and both assignments of the original operands.
            for i in 0..2 {
                for j in 0..2 {
                    if self.is_interrupted() {
                        return None;
                    }
                    let mut proof = ts.clone();
                    if let Some(inv) =
                        shift_cover(&mut proof, &layout, i, j, || self.is_interrupted())
                    {
                        proof.bad[0] = proof.rel.new_or([!inv, ts.bad[0]]);
                        return Some(crate::BlProof::new(proof));
                    }
                }
            }
            return None;
        }
        if !self.cfg.adaptive
            || !ts.constraint.is_empty()
            || ts.bad.len() != 1
            || !(160..=512).contains(&ts.latch.len())
            || !(2..=5).contains(&((ts.latch.len() - 2) % 32))
            || !(ts.latch.len()..=2 * ts.latch.len()).contains(&ts.input.len())
            || !(8192..=100000).contains(&ts.rel.num_var())
            || self.is_interrupted()
        {
            return None;
        }
        let mut proof = ts.clone();
        let inv = find(&mut proof, || self.is_interrupted())?;
        proof.bad[0] = proof.rel.new_or([!inv, ts.bad[0]]);
        Some(crate::BlProof::new(proof))
    }
}
fn plus(t: &mut Transys, x: &[Lit], y: &[Lit]) -> Vec<Lit> {
    let mut c = Lit::FALSE;
    let mut v = vec![];
    for (&a, &b) in x.iter().zip(y).rev() {
        let d = t.rel.new_xor(a, b);
        v.push(t.rel.new_xor(d, c));
        let l = t.rel.new_and([a, b]);
        let r = t.rel.new_and([d, c]);
        c = t.rel.new_or([l, r]);
    }
    v.reverse();
    v
}
fn signed(x: &[Lit]) -> Vec<Lit> {
    let mut v = vec![x[0]; 32];
    v.extend_from_slice(x);
    v
}

// Remove the multiplier cones from both copies of the relation. Shared
// nodes can also become free. This only adds possible transitions, so
// UNSAT still proves the obligation. The three arithmetic implications
// below are the only facts needed about the removed comparators.
fn abstract_steps(
    t: &Transys,
    sum: Lit,
    product: Lit,
) -> (
    crate::transys::unroll::TransysUnroll<Transys>,
    cadical::CaDiCaL,
) {
    let omitted = t.rel.fanins([sum.var(), product.var()]);
    let mut unroll = crate::transys::unroll::TransysUnroll::new(t);
    unroll.unroll();
    let mut s = cadical::CaDiCaL::new();
    s.new_var_to(unroll.max_var);
    for k in 0..2 {
        for (var, clauses) in t.rel.iter() {
            if omitted.contains(&var) {
                continue;
            }
            for clause in clauses {
                let c = clause
                    .iter()
                    .map(|&l| unroll.lit_next(l, k))
                    .collect::<Vec<_>>();
                s.add_clause(&c);
            }
        }
    }
    for c in t.constraint() {
        s.add_clause(&[c]);
    }
    (unroll, s)
}

fn shift_cover(
    t: &mut Transys,
    layout: &crate::transys::product::Shift,
    i: usize,
    j: usize,
    stop: impl Fn() -> bool,
) -> Option<Lit> {
    let (sum, product) = (layout.total, layout.product);
    let word = |v: &[logicrs::Var]| v.iter().map(|x| x.lit()).collect::<Vec<_>>();
    let next = |v: &[Lit]| v.iter().map(|&x| t.next(x)).collect::<Vec<_>>();
    let words = [
        &layout.accumulator,
        &layout.remaining[i],
        &layout.remaining[1 - i],
        &layout.operands[j],
        &layout.operands[1 - j],
    ]
    .map(|w| word(w));
    let successors = words.each_ref().map(|w| next(w));
    let [z, x, y, a, b] = words.each_ref().map(Vec::as_slice);
    let [nz, nx, ny, na, nb] = successors.each_ref().map(Vec::as_slice);
    let control = word(&layout.control);
    let (ctr, pc) = control.split_at(32);
    let zero = constant(t, y, 0);
    let off = constant(t, nz, 0);
    let samex = eq(t, nx, &signed(na));
    let samey = eq(t, ny, &signed(nb));
    let init = t.rel.new_and([off, samex, samey]);
    let u = eq(t, a, na);
    let v = eq(t, b, nb);
    let mut dbl = x[1..].to_vec();
    dbl.push(Lit::FALSE);
    let w = eq(t, nx, &dbl);
    let mut half = vec![Lit::FALSE];
    half.extend_from_slice(&y[..63]);
    let q = eq(t, ny, &half);
    let inc = plus(t, x, z);
    let add = eq(t, nz, &inc);
    let same = eq(t, nz, z);
    let even = t.rel.new_or([y[63], same]);
    let odd = t.rel.new_or([!y[63], add]);
    let step = t.rel.new_and([sum, u, v, w, q, even, odd]);
    let mut cases = vec![];
    for i in 0..=32 {
        let c = constant(t, ctr, i);
        let hi = constant(t, &y[..32 + i as usize], 0);
        cases.push(t.rel.new_and([c, hi]));
    }
    let bound = t.rel.new_or(cases);

    // Test the one-hot control abstraction. A location whose successor
    // might be bad needs the arithmetic relation and the shift bound.
    let (temp, mut class) = abstract_steps(t, sum, product);
    let bad = temp.lit_next(t.bad[0], 1);
    let mut terms = vec![];
    for i in 0..pc.len() {
        if stop() {
            return None;
        }
        let label = pc
            .iter()
            .enumerate()
            .map(|(j, &l)| l.not_if(j != i))
            .collect::<Vec<_>>();
        let mut assump = label.clone();
        assump.push(t.bad[0]);
        if class.solve_limited(&assump, 500)? {
            continue;
        }
        *assump.last_mut()? = bad;
        let p = t.rel.new_and(label);
        terms.push(if class.solve_limited(&assump, 500)? {
            t.rel.new_and([p, bound, sum])
        } else {
            p
        });
    }
    if terms.is_empty() {
        return None;
    }
    let inv = t.rel.new_or(terms.iter().copied());
    let mut sr = cadical::CaDiCaL::new();
    t.load_trans(&mut sr, false);
    t.load_init(&mut sr);
    if sr.solve_limited(&[!inv], 1000)? {
        return None;
    }
    let (unroll, mut s) = abstract_steps(t, sum, product);
    let nsum = unroll.lit_next(sum, 1);
    // sum is ab = z+xy. When y=0 the exit comparison follows.
    // At entry x and y are the sign-extended operands and z=0.
    // On a shift, 2x floor(y/2) + x(y mod 2) = xy modulo 2^64.
    s.add_clause(&[!sum, !zero, product]);
    s.add_clause(&[!init, nsum]);
    s.add_clause(&[!step, nsum]);
    if s.solve_limited(&[inv, t.bad[0]], 1000)? {
        return None;
    }
    let n = unroll.lit_next(inv, 1);
    for p in terms {
        if stop() || s.solve_limited(&[p, !n], 20000)? {
            return None;
        }
    }
    Some(inv)
}
