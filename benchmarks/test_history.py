import unittest

from history import report, sources, summary


def pair(base, new):
    return {
        "base": "TIMEOUT" if base is None else "SAT",
        "base_s": str(60 if base is None else base),
        "new": "TIMEOUT" if new is None else "SAT",
        "new_s": str(60 if new is None else new),
    }


class HistoryTest(unittest.TestCase):
    def test_source_groups_retain_distinct_years_and_nested_paths(self):
        cases = ["2025/b/c.aig", "2024/a/p/c.aig", "2025/a/p/c.aig"]
        self.assertEqual(list(sources(cases)), [("a", set(cases[1:])), ("b", {cases[0]})])

    def test_timeouts_and_small_regressions(self):
        first = {"gain": pair(None, 2), "loss": pair(2, None), "both": pair(None, None),
                 "slow": pair(1, 1.1), "large": pair(1, 2), "change": pair(None, None)}
        second = {**first, "loss": pair(2, 1), "change": pair(None, 5)}
        stats = summary(first, [first, second])
        self.assertEqual(stats.always, 3)
        self.assertEqual(stats.never, 1)
        self.assertEqual(stats.changes, ["change", "loss"])
        self.assertEqual(stats.losses, ["loss"])
        self.assertEqual(stats.slower, ["large", "slow"])
        self.assertEqual(stats.persistent, ["large"])

    def test_detect_conflict_when_baselines_time_out(self):
        yes = {"m": pair(None, 5)}
        no = {"m": {**pair(None, 4), "new": "UNSAT"}}
        with self.assertRaisesRegex(ValueError, "verdict changed"):
            summary(yes, [yes, no])

    def test_duplicate_revision(self):
        with self.assertRaisesRegex(ValueError, "distinct"):
            report(["a", "a"])


if __name__ == "__main__":
    unittest.main()
