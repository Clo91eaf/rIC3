//! Prove a controller invariant using conditional equality of word differences.
use crate::transys::{Transys, TransysIf, product::guarded::Guarded, unroll::TransysUnroll};
use logicrs::{Lit, satif::Satif};

pub(super) fn close(t: &mut Transys, stop: impl Fn() -> bool) -> Option<Lit> {
    let layout = Guarded::read(t)?;
    let (sum, exit) = (layout.total, layout.exit);
    let pc = &layout.control;
    let rel = t.rel.new_and([sum, layout.low[0], layout.low[1]]);
    let zero = super::constant(t, &layout.residual, 0);
    let mut guards = vec![];
    for i in 0..pc.len() {
        let g = t
            .rel
            .new_and(pc.iter().enumerate().map(|(j, &l)| l.not_if(j != i)));
        guards.push((g, t.rel.new_and([g, rel])));
    }
    // Leave the two comparisons unconstrained and learn only implications
    // established by polynomial expansion. This overapproximates the DAG.
    let pure = layout.input_cones(t);
    let mut unroll = TransysUnroll::new(t);
    unroll.unroll();
    let mut s = cadical::CaDiCaL::new();
    s.new_var_to(unroll.max_var);
    for k in 0..2 {
        for (var, clauses) in t.rel.iter() {
            if pure[usize::from(var)] || var == sum.var() || var == exit.var() {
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
    let next = |x| unroll.lit_next(x, 1);
    // Strengthen one-hot control locations which might enter a bad state.
    // Neither exclusivity nor reachability of the labels is assumed.
    let mut chosen = vec![];
    for (g, h) in guards {
        if stop() {
            return None;
        }
        if s.solve_limited(&[g, t.bad[0]], 500)? {
            continue;
        }
        let need = s.solve_limited(&[g, next(t.bad[0])], 500)?;
        chosen.push(if need { h } else { g });
    }
    s.add_clause(&[!rel, !zero, exit]);
    let mut init = cadical::CaDiCaL::new();
    t.load_trans(&mut init, false);
    t.load_init(&mut init);
    let missing = chosen.iter().map(|&p| !p).collect::<Vec<_>>();
    if chosen.is_empty() || init.solve_limited(&missing, 2000)? {
        return None;
    }
    let mut ass = missing.iter().map(|&x| next(x)).collect::<Vec<_>>();
    ass.push(Lit::FALSE);
    let mut budget = 12;
    for &g in &chosen {
        if s.solve_limited(&[g, t.bad[0]], 500)? {
            return None;
        }
        *ass.last_mut()? = g;
        while s.solve_limited(&ass, 5000)? {
            if budget == 0 || stop() {
                return None;
            }
            budget -= 1;
            let val = |x| s.sat_value(x).unwrap_or(false);
            if val(next(sum)) {
                return None;
            }
            let mut fixed = layout
                .selectors
                .iter()
                .chain(pc)
                .map(|&x| x.not_if(!val(x)))
                .collect::<Vec<_>>();
            let assume = val(rel);
            if assume {
                fixed.extend(layout.low);
            }
            layout.step(t, &fixed, assume)?;
            let mut clause = fixed.iter().map(|&x| !x).collect::<Vec<_>>();
            if assume {
                clause.push(!sum);
            }
            clause.push(next(sum));
            s.add_clause(&clause);
        }
    }
    Some(t.rel.new_or(chosen))
}
