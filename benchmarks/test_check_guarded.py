import itertools
import unittest

from check_guarded import (comparisons, implication, reduce_under, relaxed,
                           replace_inputs, substitutions)


class GuardedTest(unittest.TestCase):
    # Equality of x and y using two disjoint conjunctions.
    gates = {3: (4, 3), 4: (5, 2), 5: (9, 7)}

    def test_only_positive_equalities_are_forced(self):
        tests = comparisons(self.gates)
        self.assertEqual(tests, {10: [(4, 2)]})
        self.assertEqual(substitutions(10, self.gates, 2, tests), {1: 4})
        self.assertFalse(substitutions(11, self.gates, 2, tests))
        changed = self.gates.copy()
        changed[4] = (5, 3)
        self.assertNotIn(10, comparisons(changed))

    def test_word_difference_under_guards(self):
        bits = [(2, 4), (7, 9)]
        for x, y in itertools.product((0, 1), repeat=2):
            guards = [2 + (1 - x), 4 + (1 - y)]
            diff = reduce_under(self.gates, bits, guards)
            left = x + 2 * (1 - y * (1 - x))
            right = y + 2 * (1 - x * (1 - y))
            self.assertEqual(diff.get(frozenset(), 0), ((left - right) % 4) << 62)
        before = reduce_under(self.gates, [(2, 4)], [])
        swapped = reduce_under(self.gates, [(4, 2)], [])
        changed = reduce_under(self.gates, [(3, 4)], [])
        self.assertTrue(implication(before, swapped))
        self.assertFalse(implication(before, changed))
        with self.assertRaises(ValueError):
            reduce_under(self.gates, bits, [6, 7])

    def test_substitution_into_fresh_copy(self):
        # x = x & !y is cyclic as an input assignment. Substitution
        # must reference the original gate without assuming a fixed point.
        gates, bits = replace_inputs(self.gates, [(2, 4)], {1: 8})
        self.assertEqual(bits, [(8, 4)])
        self.assertEqual(gates[4], (5, 2))
        self.assertTrue(all(max(a, b) < 2 * k for k, (a, b) in gates.items()))
        self.assertTrue(implication({}, reduce_under(gates, bits, [3, 5])))

    def test_relaxation_drops_only_requested_gate_definitions(self):
        def accepted(omit):
            clauses = list(relaxed(self.gates, 10, omit))
            return {(v[0], v[1]) for v in itertools.product((False, True), repeat=6)
                    if all(any(v[abs(x)-1] == (x > 0) for x in c) for c in clauses)}

        self.assertEqual(accepted(set()), {(False, False), (True, True)})
        self.assertEqual(len(accepted({10})), 4)
