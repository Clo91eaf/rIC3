//! Preserve exactly the possible guard valuations in the outer query.
//! Allow limited clause growth to remove more variables, then compact
//! the surviving variables. Unit propagation inside a case still uses
//! the original CNF and its original numbering.
use super::{CaDiCaL, Lit, Satif, Var, idx};

fn normalize(c: &mut Vec<Lit>) -> bool {
    c.sort_unstable_by_key(|l| (idx(*l), l.polarity()));
    c.dedup();
    !c.windows(2).any(|a| a[0] == !a[1])
}

pub(super) fn load(mut cnf: Vec<Vec<Lit>>, pinned: &mut [Lit], solver: &mut CaDiCaL) {
    let count = solver.num_var();
    let mut occ = vec![vec![]; count * 2];
    let mut frozen = vec![false; count];
    for &l in pinned.iter() {
        frozen[idx(l)] = true;
    }
    let pos = |l: Lit| 2 * idx(l) + l.polarity() as usize;
    // An empty vector denotes a deleted clause. Pass any real empty
    // clause to SAT immediately, including resolvents of opposing units.
    for (j, c) in cnf.iter_mut().enumerate() {
        if c.is_empty() {
            solver.add_clause(&[]);
            return;
        }
        if !normalize(c) {
            c.clear();
            continue;
        }
        for &l in c.iter() {
            occ[pos(l)].push(j);
        }
    }
    // Adjacent gates can become cheap to eliminate after other
    // definitions disappear. Revisit both directions a bounded number
    // of times. Each eliminated variable creates at most two extra clauses.
    for i in (0..4).flat_map(|_| (1..count).rev().chain(1..count)) {
        if frozen[i] {
            continue;
        }
        let v = Var::new(i);
        let k = 2 * i;
        occ[k].retain(|&x| !cnf[x].is_empty());
        occ[k + 1].retain(|&x| !cnf[x].is_empty());
        let (p, n) = (occ[k].len(), occ[k + 1].len());
        let pairs = p.saturating_mul(n);
        if p + n == 0 || pairs > (p + n + 2).min(16) {
            continue;
        }
        if pairs > 0 && occ[k].iter().chain(&occ[k + 1]).any(|&x| cnf[x].len() > 12) {
            continue;
        }
        let mut resolvents = vec![];
        for &x in &occ[k] {
            for &y in &occ[k + 1] {
                let mut r: Vec<_> = cnf[x]
                    .iter()
                    .chain(&cnf[y])
                    .copied()
                    .filter(|l| l.var() != v)
                    .collect();
                if r.is_empty() {
                    solver.add_clause(&[]);
                    return;
                }
                if normalize(&mut r) {
                    resolvents.push(r);
                }
            }
        }
        for j in occ[k].drain(..) {
            cnf[j].clear();
        }
        for j in occ[k + 1].drain(..) {
            cnf[j].clear();
        }
        for c in resolvents {
            for &l in &c {
                occ[pos(l)].push(cnf.len());
            }
            cnf.push(c);
        }
        frozen[i] = true;
    }
    // Keep guard variables even when all their clauses disappeared.
    // Make no changes to the signs or relative order of the remaining
    // variables. Zero stays reserved for the constant.
    let mut live = vec![false; count];
    for &l in pinned.iter().chain(cnf.iter().flatten()) {
        live[idx(l)] = true;
    }
    let mut dense = vec![Var::CONST; count];
    let mut next = 1;
    for i in 1..count {
        if live[i] {
            dense[i] = Var::new(next);
            next += 1;
        }
    }
    let rename = |l: &mut Lit| *l = dense[idx(*l)].lit().not_if(!l.polarity());
    pinned.iter_mut().for_each(rename);
    for c in &mut cnf {
        if !c.is_empty() {
            c.iter_mut().for_each(rename);
            solver.add_clause(c);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn elimination_preserves_every_guard_assignment() {
        let mut seed = 17u32;
        let mut next = || {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            seed >> 8
        };
        let vars: Vec<_> = (1..=6).map(|i| Var::new(i).lit()).collect();
        let guards = [vars[1], !vars[3], vars[5]];
        for trial in 0..256 {
            let mut cnf = vec![];
            for _ in 0..(trial % 20) {
                let len = 1 + next() % 5;
                cnf.push(
                    (0..len)
                        .map(|_| {
                            let j = next() as usize % 12;
                            vars[j / 2].not_if(j % 2 == 1)
                        })
                        .collect::<Vec<_>>(),
                );
            }
            match trial {
                0 => cnf.push(vec![]),
                1 => cnf.extend([vec![vars[0]], vec![!vars[0]]]),
                2 => cnf.push(vec![vars[0], vars[1], !vars[0]]),
                _ => {}
            }
            let mut solver = CaDiCaL::new();
            solver.new_var_to(Var::new(6));
            let mut mapped = guards;
            load(cnf.clone(), &mut mapped, &mut solver);
            for code in 0..8 {
                let query: Vec<_> = mapped
                    .iter()
                    .enumerate()
                    .map(|(i, &l)| l.not_if(code & (1 << i) == 0))
                    .collect();
                let possible = (0..64).any(|bits| {
                    let holds = |&l: &Lit| (bits & (1 << (idx(l) - 1)) != 0) == l.polarity();
                    guards
                        .iter()
                        .enumerate()
                        .all(|(i, l)| holds(l) == (code & (1 << i) != 0))
                        && cnf.iter().all(|c| c.iter().any(holds))
                });
                assert_eq!(solver.solve(&query), possible, "trial {trial}, code {code}");
            }
        }
    }
}
