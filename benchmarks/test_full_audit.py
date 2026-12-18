import unittest

from full_audit import timeout_budget


def row(seconds):
    return {"base_s": "60", "new": "TIMEOUT" if seconds == 60 else "UNSAT",
            "new_s": str(seconds)}


class TimeoutBudgetTest(unittest.TestCase):
    def test_unchanged_timeouts_still_cost_the_full_deadline(self):
        # 12 rows give a 72 s budget. Existing answers use 9 s.
        rows = [row(1)] * 9 + [row(60)] * 3
        self.assertEqual(list(timeout_budget(rows)), [(2, 1.5), (3, 21.0)])

    def test_zero_seconds_cannot_pay_for_an_answer(self):
        rows = [row(12)] + [row(60)]
        self.assertEqual(list(timeout_budget(rows)), [])
        self.assertEqual(list(timeout_budget([row(15)])), [])

    def test_even_an_unneeded_extra_solve_has_a_deadline(self):
        rows = [row(1)] * 12 + [row(60)]
        self.assertEqual(list(timeout_budget(rows)), [(1, 60.0)])
