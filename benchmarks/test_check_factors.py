"""Exhaustive tests for the independent induction case decomposition."""

import itertools
import tempfile
import unittest
from pathlib import Path

from check_factors import factor, read_aag, substitute


def satisfiable(circuit):
    inputs, gates, root = circuit
    for bits in itertools.product([0, 1], repeat=inputs):
        values = [0, *bits]

        def value(edge):
            return values[edge // 2] ^ (edge % 2)

        for a, b in gates:
            values.append(value(a) & value(b))
        if value(root):
            return True
    return False


class Decomposition(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)

    def sat(self, name):
        return satisfiable(read_aag(self.work / (name + '.aag')))

    def test_unforced_substitution_is_detected(self):
        # The query a & b does not determine the third input.
        circuit = (3, [(2, 4)], 8)
        hints = dict(condition=2, substitutions=[[2, 1], [4, 6]])
        substitute(self.work, circuit, hints)
        self.assertTrue(self.sat('forced'))
        hints['substitutions'] = [[2, 1], [4, 1]]
        reduced = substitute(self.work, circuit, hints)
        self.assertFalse(self.sat('forced'))
        self.assertTrue(satisfiable(reduced))

    def test_false_replacement_can_hide_a_satisfying_assignment(self):
        # x = a & b, y = a & !b, root = x & !y.
        circuit = (3, [(2, 4), (2, 5), (8, 11)], 12)
        self.assertTrue(satisfiable(circuit))
        factor(self.work, circuit, dict(selectors=[], bus=[1, 2], outputs=[[5, 4]]))
        self.assertFalse(self.sat('tail'))
        self.assertTrue(self.sat('block'))
        factor(self.work, circuit, dict(selectors=[[1, 2]], bus=[3], outputs=[[5, 4]]))
        self.assertTrue(self.sat('selectors'))
        with self.assertRaisesRegex(ValueError, "incomplete cut"):
            factor(self.work, circuit, dict(selectors=[], bus=[1], outputs=[[5, 4]]))

    def test_true_replacement_with_shared_selectors(self):
        # The two selectors represent a & b and b & a.
        circuit = (3, [(2, 4), (4, 2), (8, 6), (10, 6), (12, 15)], 16)
        self.assertFalse(satisfiable(circuit))
        factor(self.work, circuit, dict(selectors=[[4, 5]], bus=[3], outputs=[[7, 6]]))
        for name in ('selectors', 'block', 'tail'):
            self.assertFalse(self.sat(name))


if __name__ == '__main__':
    unittest.main()
