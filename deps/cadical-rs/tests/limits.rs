use logicrs::satif::Satif;
use satif_cadical::CaDiCaL;

#[test]
fn root_values_exclude_temporary_assumptions() {
    let mut s = CaDiCaL::without_inprocessing();
    let a = s.new_var().lit();
    let b = s.new_var().lit();
    s.add_clause(&[a, !b]);
    assert!(s.solve(&[b]));
    assert_eq!(s.root_value(a), None);
    assert_eq!(s.root_value(!b), None);
    s.add_clause(&[!a]);
    s.solve_limited(&[], 0);
    assert_eq!(s.root_value(!a), Some(true));
    assert_eq!(s.root_value(b), Some(false));
}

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

#[test]
fn repeated_bit_checks_can_reuse_a_solver_without_inprocessing() {
    let mut s = CaDiCaL::without_inprocessing();
    let a = s.new_var().lit();
    let b = s.new_var().lit();
    s.add_clause(&[a, !b]);
    assert_eq!(s.solve_limited(&[!a, b], 100), Some(false));
    assert!(s.unsat_has(!a) && s.unsat_has(b));
    assert!(s.solve(&[a, !b]));
    s.add_clause(&[!a, b]);
    assert!(!s.solve(&[a, !b]));
    assert!(s.solve(&[!a, !b]));
}

#[test]
fn frozen_comparison_operands_survive_preprocessing() {
    for rounds in [1, 3] {
        let mut s = CaDiCaL::for_comparisons();
        let a = s.new_var().lit();
        let wire = s.new_var().lit();
        let b = s.new_var().lit();
        for (x, y) in [(a, wire), (wire, b)] {
            s.add_clause(&[!x, y]);
            s.add_clause(&[x, !y]);
        }
        s.set_frozen(a.var(), true);
        s.set_frozen(b.var(), true);
        assert_ne!(s.simplify_with_rounds(rounds), Some(false));
        for (x, y) in [(a, !b), (!a, b)] {
            assert_eq!(s.solve_limited(&[x, y], 100), Some(false));
            s.add_clause(&[!x, !y]);
        }
        assert!(s.solve(&[a, b]));
        assert!(s.solve(&[!a, !b]));
    }
}

#[test]
fn focused_search_returns_a_core_for_only_this_branch() {
    let mut s = CaDiCaL::focused();
    let a = s.new_var().lit();
    let b = s.new_var().lit();
    let c = s.new_var().lit();
    s.add_clause(&[!a, b, c]);
    s.add_clause(&[!a, b, !c]);
    assert_eq!(s.solve_limited(&[a, !b], 100), Some(false));
    assert!(s.unsat_has(a) && s.unsat_has(!b));
    assert_eq!(s.solve_limited(&[!a, !b], 100), Some(true));
    assert_eq!(s.solve_limited(&[a, b], 100), Some(true));
}
