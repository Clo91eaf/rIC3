import tempfile
import unittest
from pathlib import Path

from full_audit import paired_costs
from history import load, report, sources, subsets, summary


def pair(base, new):
    return {
        "base": "TIMEOUT" if base is None else "SAT",
        "base_s": str(60 if base is None else base),
        "new": "TIMEOUT" if new is None else "SAT",
        "new_s": str(60 if new is None else new),
    }


class HistoryTest(unittest.TestCase):
    def test_hard_group_offline_and_with_competition_index(self):
        names = set(load("34a00a5"))
        groups = dict(subsets(names, None))
        hard = groups["over 60s or unsolved"]
        self.assertEqual(len(hard), 106)
        self.assertTrue(hard <= groups["outside sample"])
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "hwmcc25-bitlevel-safety.csv"
            first = min(hard)
            rows = ["benchmark,config,result,time_real\n"]
            for name in names:
                outcome = "unknown,0" if name == first else "sat,61" if name in hard else "unsat,60"
                rows.append(f"{name},ric3,{outcome}\n")
            path.write_text("".join(rows))
            self.assertEqual(dict(subsets(names, path.parent)), groups)
            path.write_text(path.read_text().replace("unknown,0", "sat,60"))
            with self.assertRaisesRegex(ValueError, "disagrees"):
                dict(subsets(names, path.parent))

    def test_paired_costs_include_losses_and_all_timeouts(self):
        rows = [pair(None, 2), pair(4, None), pair(None, None), pair(1, 2), pair(8, 3)]
        self.assertEqual(list(paired_costs(rows)), [
            ("both solved", 2, 9, 5),
            ("candidate only", 1, 60, 2),
            ("baseline only", 1, 4, 60),
            ("both timeout", 1, 60, 60),
        ])
        self.assertEqual(list(paired_costs(rows[:1]))[2], ("baseline only", 0, 0, 0))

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
