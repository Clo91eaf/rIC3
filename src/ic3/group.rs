//! Discover mutually inductive register equalities in constrained datapaths.
//! Each candidate literal is false at reset. A class represents the claim
//! that all its signed literals are equal, including in the successor.
use super::sim::{evaluate, read};
use crate::transys::{Transys, TransysIf, certify::Restore};
use giputils::hash::GHashMap;
use logicrs::{Lit, VarLMap, satif::Satif};
use rand::{RngExt, SeedableRng, rngs::SmallRng};

fn next(ts: &Transys, x: Lit) -> Lit {
    if x.var().is_constant() { x } else { ts.next(x) }
}

// Splitting never introduces a relation between previously separate
// classes. Singleton literals are unconstrained on subsequent steps.
fn refine<T: Eq + std::hash::Hash>(groups: &mut Vec<Vec<Lit>>, value: impl Fn(Lit) -> T) -> bool {
    let mut split = false;
    let mut parts = vec![];
    let mut labels = GHashMap::default();
    for g in groups.drain(..) {
        labels.clear();
        for x in g {
            let index = *labels.entry(value(x)).or_insert_with(|| {
                parts.push(Vec::new());
                parts.len() - 1
            });
            parts[index].push(x);
        }
        split |= labels.len() > 1;
    }
    parts.retain(|p| p.len() > 1);
    *groups = parts;
    split
}

fn discover(ts: &Transys, minimum: usize) -> Option<VarLMap> {
    let mut initial = vec![Lit::FALSE];
    for x in ts.latch() {
        if let Some(b) = ts.init(x).and_then(|l| l.try_constant()) {
            initial.push(x.lit().not_if(b));
        }
    }
    let mut groups = vec![initial];
    let mut rng = SmallRng::seed_from_u64(729);
    let mut words = vec![0u64; ts.rel.num_var()];
    let mut gates = vec![];
    for (v, cs) in ts.rel.iter().skip(1) {
        for c in cs {
            let (&x, args) = c.as_slice().split_last()?;
            if x.polarity() {
                gates.push((v, args));
            }
        }
    }
    for _ in 0..12 {
        // Unconstrained simulation may discard useful equalities, but
        // only the SAT query below can authorize a substitution.
        for _ in 0..12 {
            for v in ts.latch().chain(ts.input()) {
                words[usize::from(v)] = rng.random();
            }
            for g in &groups {
                let val = read(&words, g[0]);
                for &x in &g[1..] {
                    words[usize::from(x.var())] = if x.polarity() { val } else { !val };
                }
            }
            evaluate(&gates, &mut words);
            if !refine(&mut groups, |x| read(&words, next(ts, x))) {
                break;
            }
        }
        let mut map = VarLMap::new();
        let mut different = vec![];
        for g in &groups {
            let a = g[0];
            let an = next(ts, a);
            for &b in &g[1..] {
                map.insert_lit(b, a);
                let bn = next(ts, b);
                if an != bn {
                    different.push((an, bn));
                }
            }
        }
        if different.len() < minimum {
            return None;
        }
        if different.is_empty() {
            return Some(map);
        }
        let mut sat = cadical::CaDiCaL::new();
        ts.load_trans(&mut sat, true);
        for (&v, &l) in map.iter() {
            sat.add_clause(&[v.lit(), !l]);
            sat.add_clause(&[!v.lit(), l]);
        }
        let mut errors = vec![];
        for (a, b) in different {
            let d = sat.new_var().lit();
            // A selected pair has opposite successor values.
            sat.add_clause(&[!d, a, b]);
            sat.add_clause(&[!d, !a, !b]);
            errors.push(d);
        }
        sat.add_clause(&errors);
        if !sat.solve_limited(&[], 3000)? {
            return Some(map);
        }
        if !refine(&mut groups, |x| sat.sat_value(next(ts, x)).unwrap_or(false)) {
            return None;
        }
    }
    None
}

pub(super) fn reduce(ts: &mut Transys, rst: &mut Restore) {
    if !(1024..=8192).contains(&ts.latch.len())
        || ts.constraint.is_empty()
        || ts.input.len() * 4 >= ts.latch.len()
        || ts.init.len() * 4 < ts.latch.len()
        || ts.rel.num_var() > 5 * ts.latch.len()
    {
        return;
    }
    // Only reorder the IC3 cone for a substantial set of distinct
    // next-state functions. Identical drivers are already cheap to lift.
    if let Some(map) = discover(ts, ts.init.len().div_ceil(100)) {
        log::info!("IC3 proved {} simultaneous register equalities", map.len());
        ts.replace(&map, rst);
        ts.simplify(rst);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn coupled_pairs_need_each_other_in_the_inductive_step() {
        let mut ts = Transys::new();
        let a = ts.new_var();
        ts.add_input(a);
        let x = ts.new_var();
        let y = ts.new_var();
        let z = ts.new_var();
        let w = ts.new_var();
        let nx = ts.rel.new_xnor(z.lit(), a.lit());
        let ny = ts.rel.new_xnor(!w.lit(), a.lit());
        ts.add_latch(x, Some(Lit::FALSE), nx);
        ts.add_latch(y, Some(Lit::FALSE), ny);
        ts.add_latch(z, Some(Lit::FALSE), x.lit());
        ts.add_latch(w, Some(Lit::TRUE), !y.lit());
        let xy = ts.rel.new_xnor(x.lit(), y.lit());
        ts.bad.push(!xy);
        let mut sat = cadical::CaDiCaL::new();
        ts.load_trans(&mut sat, true);
        assert!(sat.solve(&[xy, nx, !ny]));
        assert!(sat.solve(&[z.lit(), !w.lit(), x.lit(), !y.lit()]));
        let map = discover(&ts, 1).unwrap();
        assert_eq!(map.len(), 2);
        assert_eq!(map.map_lit(y.lit()), Some(x.lit()));
        assert_eq!(map.map_lit(w.lit()), Some(!z.lit()));
        let mut rst = Restore::new(&ts);
        let mut reduced = ts.clone();
        reduced.replace(&map, &mut rst);
        assert_eq!(rst.eq_invariant().len(), 4);
        assert_eq!(reduced.latch.len(), 2);
        ts.next.insert(w, y.lit());
        assert!(discover(&ts, 1).is_none());
    }

    #[test]
    fn free_initial_latches_are_never_identified_with_constants() {
        let mut ts = Transys::new();
        let a = ts.new_var();
        let b = ts.new_var();
        ts.add_latch(a, None, Lit::FALSE);
        ts.add_latch(b, Some(Lit::FALSE), Lit::FALSE);
        let map = discover(&ts, 0).unwrap();
        assert!(!map.contains_key(&a));
        assert_eq!(map.map_lit(b.lit()), Some(Lit::FALSE));
    }
}
