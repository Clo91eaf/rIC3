//! Prove modular loop properties using SAT closure over guarded word equalities.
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
