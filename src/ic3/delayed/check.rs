//! Discharge two-step implications on the original transition system.
use crate::transys::{Transys, TransysIf, unroll::TransysUnroll};
use cadical::CaDiCaL;
use logicrs::{Lit, satif::Satif};
pub type Stage = Vec<Vec<Lit>>;
// In the final window both endpoints must satisfy the same clauses.
// Query one next-state clause at a time, limiting decisions to its fanins.
// A local SAT result can be incomplete, so let the full check decide on a miss.
pub fn locally_closed(ts: &Transys, stage: &Stage, stop: &impl Fn() -> bool) -> bool {
    let mut u = TransysUnroll::new(ts);
    u.unroll_to(1);
    let pair = u.compile();
    let mut solver = crate::gipsat::DagCnfSolver::new(&pair.rel);
    for clause in stage {
        solver.add_clause(clause);
    }
    for c in pair.constraint() {
        solver.add_clause(&[c]);
    }
    let mut denied = Vec::new();
    for clause in stage {
        if stop() {
            return false;
        }
        denied.clear();
        denied.extend(clause.iter().map(|&lit| !pair.next(lit)));
        if solver.solve(&denied) {
            return false;
        }
    }
    true
}

pub fn verify(
    ts: &Transys,
    stages: &[Stage],
    local: bool,
    stop: impl Fn() -> bool,
) -> Result<(), String> {
    if ts.bad.is_empty() || !ts.justice.is_empty() || stages.is_empty() {
        return Err("expected safety properties and a nonempty proof".into());
    }
    let mut u = TransysUnroll::new(ts);
    u.unroll_to(2);
    for k in 0..=stages.len() {
        if stop() {
            return Err("interrupted".into());
        }
        let mut solver = CaDiCaL::new();
        solver.new_var_to(u.max_var);
        if k == 0 {
            ts.load_init(&mut solver);
        } else {
            for clause in &stages[k - 1] {
                solver.add_clause(clause);
            }
        }
        // A violation need not have a legal continuation. Only load the
        // second frame's constraints after checking the first frame.
        for t in 0..2 {
            u.load_trans(&mut solver, t, true);
            for (i, &bad) in ts.bad.iter().enumerate() {
                if solver.solve(&[u.lit_next(bad, t)]) {
                    return Err(format!("stage {k} allows bad[{i}] at offset {t}"));
                }
            }
        }
        let target = &stages[k.min(stages.len() - 1)];
        if local && k == stages.len() && locally_closed(ts, target, &stop) {
            log::debug!(
                "stage {k} checked both frames and {} local implications",
                target.len()
            );
            continue;
        }
        for (batch, clauses) in target.chunks(128).enumerate() {
            if stop() {
                return Err("interrupted".into());
            }
            // Each selector implies that all literals in one clause
            // are false. Inactive selectors impose no restrictions.
            let enable = solver.new_var().lit();
            let mut any = vec![!enable];
            for clause in clauses {
                let select = solver.new_var().lit();
                any.push(select);
                for &lit in clause {
                    solver.add_clause(&[!select, !u.lit_next(lit, 2)]);
                }
            }
            solver.add_clause(&any);
            if solver.solve(&[enable]) {
                let pos = any[1..]
                    .iter()
                    .position(|&x| solver.sat_value(x) == Some(true))
                    .unwrap();
                return Err(format!(
                    "stage {k} does not imply target clause {}",
                    batch * 128 + pos + 1
                ));
            }
        }
        log::debug!(
            "stage {k} checked both frames and {} target clauses",
            target.len()
        );
    }
    Ok(())
}
