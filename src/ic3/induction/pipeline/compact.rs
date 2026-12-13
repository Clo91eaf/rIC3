//! Rebuild the comparison after the stage invariants and the necessary
//! guard have been proved. Every model of the guarded query must extend
//! to a model here with the same values at all requested outputs.
use super::{K, Pipeline};
use crate::transys::{Transys, TransysIf, product::Circuit, unroll::TransysUnroll};
use cadical::CaDiCaL;
use giputils::hash::GHashMap;
use logicrs::{Lit, LitVec, Var, satif::Satif};

fn id(l: Lit) -> usize {
    usize::from(l.var())
}

fn translate(map: &[Lit], l: Lit) -> Lit {
    map[id(l)].not_if(!l.polarity())
}

pub(super) fn rebuild(
    u: &TransysUnroll<Transys>,
    p: &Pipeline,
    cubes: &[LitVec],
    solver: &mut CaDiCaL,
    outputs: &mut [Lit],
    stop: &impl Fn() -> bool,
) -> Option<()> {
    let Some(circuit) = Circuit::read(u) else {
        // The original formula is still available for general CNF.
        return Some(());
    };
    // Propagate the last guard. Only permanent root assignments can be
    // substituted. A conflict limit or a model supplies no extra facts.
    solver.solve_limited(&[], 0);
    let n = usize::from(u.max_var) + 1;
    let mut map: Vec<_> = (0..n)
        .map(|i| {
            let x = Var::new(i).lit();
            match solver.root_value(x) {
                Some(true) => Lit::TRUE,
                Some(false) => Lit::FALSE,
                None => x,
            }
        })
        .collect();
    let mut gates = Vec::new();
    let mut shared = GHashMap::default();
    let mut clauses = vec![];
    for k in 0..=K {
        if stop() {
            return None;
        }
        let at = |l| u.lit_next(l, k);
        for (i, &gate) in circuit.gates.iter().enumerate() {
            let Some((a, b)) = gate else { continue };
            let z = at(Var::new(i).lit());
            let (a, b) = (translate(&map, at(a)), translate(&map, at(b)));
            let result = if a == b || b == Lit::TRUE {
                a
            } else if a == Lit::TRUE {
                b
            } else if a == !b || a == Lit::FALSE || b == Lit::FALSE {
                Lit::FALSE
            } else {
                *shared.entry((a.max(b), a.min(b))).or_insert_with(|| {
                    gates.push((z, a, b));
                    z
                })
            };
            if let Some(value) = map[id(z)].try_constant() {
                // Retain the input restriction even when every user of
                // this output has already been replaced by a constant.
                clauses.push(vec![result.not_if(!value)]);
            } else {
                map[id(z)] = result;
            }
        }
        for c in u.constraint() {
            clauses.push(vec![translate(&map, at(c))]);
        }
        // At K these clauses were proved before the guard was installed.
        for cube in cubes {
            clauses.push(cube.iter().map(|&l| translate(&map, at(!l))).collect());
        }
    }
    for &l in &p.guard {
        clauses.push(vec![translate(&map, u.lit_next(l, K))]);
    }
    clauses.retain(|c| !c.contains(&Lit::TRUE));
    let mut needed = vec![false; n];
    for l in outputs.iter_mut() {
        *l = translate(&map, *l);
        needed[id(*l)] = true;
    }
    for &l in clauses.iter().flatten() {
        needed[id(l)] = true;
    }
    for &(z, a, b) in gates.iter().rev() {
        if needed[id(z)] {
            needed[id(a)] = true;
            needed[id(b)] = true;
        }
    }

    let mut s = CaDiCaL::without_inprocessing();
    s.new_var_to(Var::CONST);
    s.add_clause(&[Lit::TRUE]);
    map[0] = Lit::FALSE;
    for (i, &live) in needed.iter().enumerate().skip(1) {
        if live {
            map[i] = s.new_var().lit();
        }
    }
    let remap = |l| translate(&map, l);
    for (z, a, b) in gates {
        if needed[id(z)] {
            let (z, a, b) = (remap(z), remap(a), remap(b));
            s.add_clause(&[a, !z]);
            s.add_clause(&[b, !z]);
            s.add_clause(&[!a, !b, z]);
        }
    }
    for mut c in clauses {
        for l in &mut c {
            *l = remap(*l);
        }
        s.add_clause(&c);
    }
    for l in outputs {
        *l = remap(*l);
    }
    log::debug!(
        "pipeline comparison reduced from {n} to {} variables",
        s.num_var()
    );
    *solver = s;
    Some(())
}

#[test]
fn projected_assignments_match_the_original_window() {
    let mut ts = Transys::new();
    let x = ts.new_var();
    let y = ts.new_var();
    let guard = ts.new_var();
    for v in [x, y, guard] {
        ts.add_input(v);
    }
    let (a, b, g) = (x.lit(), y.lit(), guard.lit());
    let keep = ts.rel.new_and([a, g]);
    let both = ts.rel.new_and([a, b]);
    let duplicate = ts.rel.new_and([b, keep]);
    let prev = super::remember(&mut ts, !both);
    let error = ts.rel.new_and([duplicate, prev]);
    ts.constraint.push(!ts.rel.new_and([!a, !b]));
    let p = Pipeline {
        stages: [a, b, prev],
        seen: prev,
        guard: vec![g],
        errors: vec![error],
        reads: vec![],
        clean: vec![],
    };
    let mut u = TransysUnroll::new(&ts);
    u.unroll_to(K);
    let at = |l| u.lit_next(l, K);
    let original = [a, b, g, !keep, both, duplicate, prev, error].map(at);
    let window = || {
        let mut s = CaDiCaL::without_inprocessing();
        s.new_var_to(u.max_var);
        s.add_clause(&[Lit::TRUE]);
        for k in 0..=K {
            u.load_trans(&mut s, k, true);
        }
        s.add_clause(&[at(g)]);
        s
    };
    let mut full = window();
    let mut reduced = window();
    let mut out = original;
    rebuild(&u, &p, &[], &mut reduced, &mut out, &|| false).unwrap();
    assert!(reduced.num_var() < full.num_var());
    assert_eq!(out[4], out[5]);
    for bits in 0..256 {
        let assign = |signals: &[Lit]| {
            signals
                .iter()
                .enumerate()
                .map(|(i, &l)| l.not_if(bits & (1 << i) == 0))
                .collect::<Vec<_>>()
        };
        assert_eq!(
            full.solve(&assign(&original)),
            reduced.solve(&assign(&out)),
            "{bits:08b}"
        );
    }
}
