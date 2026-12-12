use logicrs::satif::Satif;
use satif_cadical::CaDiCaL;

#[test]
fn exhausted_conflict_budget_is_inconclusive_and_resets() {
    let mut solver = CaDiCaL::new();
    let a = solver.new_var().lit();
    let b = solver.new_var().lit();
    for x in [a, !a] {
        for y in [b, !b] {
            solver.add_clause(&[x, y]);
        }
    }
    // The contradiction requires a decision. A budget of zero only allows
    // root propagation and must be cleared before the next solve.
    assert_eq!(solver.solve_limited(&[], 0), None);
    assert_eq!(solver.try_solve(&[], vec![]), Some(false));
}
