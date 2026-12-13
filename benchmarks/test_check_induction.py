import itertools
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from check_induction import strengthen


class PredicateTest(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.file = Path(tmp.name) / "predicate.aag"

    def combine(self, contents):
        self.file.write_text(contents)
        gates = []
        # One input, two latches. The original bad literal is the input.
        size, bad = strengthen(self.file, [(4, 0), (6, 0)], gates, 3, 2)
        self.assertEqual(size, 3 + len(gates))
        return bad, gates

    def test_bad_is_retained_for_every_predicate_value(self):
        # Predicate is !(latch0 & !latch1). Its gate number overlaps a
        # latch in the model, so the checker must renumber both fanins.
        bad, gates = self.combine("aag 3 2 0 1 1\n2\n4\n7\n6 2 5\n")
        for x, a, b in itertools.product((False, True), repeat=3):
            values = [False, x, a, b]

            def evaluate(lit):
                return values[lit // 2] ^ bool(lit & 1)

            for z, left, right in gates:
                self.assertEqual(z, 2 * len(values))
                values.append(evaluate(left) and evaluate(right))
            self.assertEqual(evaluate(bad), x or (a and not b))

    def test_no_extra_constraints_or_undefined_literals(self):
        for contents in (
            "aag 2 2 0 1 0 0 1\n2\n4\n1\n0\n",
            "aag 1 1 0 1 0\n2\n1\n",
            "aag 2 2 0 1 0\n4\n2\n1\n",
            "aag 2 2 0 1 0\n2\n4\n7\n",
            "aag 3 2 0 1 1\n2\n4\n6\n6 4 6\n",
            "aag 3 2 0 1 1\n2\n4\n6\n6 2 -1\n",
        ):
            with self.subTest(contents=contents), self.assertRaises(ValueError):
                self.combine(contents)
