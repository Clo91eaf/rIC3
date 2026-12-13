import csv
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import recheck


class RecheckTest(unittest.TestCase):
    def test_adaptive_pair_preserves_flags(self):
        with tempfile.TemporaryDirectory() as tmp:
            data = Path(tmp) / "results.csv"
            data.write_text("model,base,new,base_flags\nm,SAT,SAT,--adaptive false\n")
            out = Path(tmp) / "out.csv"
            args = ["recheck", tmp, "a", "a", str(data), "--model", "m",
                    "--repeat", "2", "--output", str(out)]
            with patch("sys.argv", args), patch("recheck.measure", return_value=("SAT", 1)) as run:
                recheck.main()
            off = ["--adaptive", "false"]
            self.assertEqual([c.args[-1] for c in run.call_args_list], [off, [], [], off])
            with out.open() as f:
                self.assertEqual([r["flags"] for r in csv.DictReader(f)],
                                 ["--adaptive false", "", "", "--adaptive false"])

    def test_rotation(self):
        pair = ["base", "new"]
        self.assertEqual(recheck.trial_order(pair, 1, 0), pair[::-1])
        self.assertEqual(recheck.trial_order(pair, 1, 1), pair)
        trio = pair + ["off"]
        self.assertEqual(recheck.trial_order(trio, 0, 2), ["off", "base", "new"])

    def test_reference(self):
        row = dict(model="m", base="TIMEOUT", new="TIMEOUT")
        self.assertIsNone(recheck.reference(row))
        self.assertEqual(recheck.reference(dict(row, expected="SAT")), "SAT")
        self.assertEqual(recheck.reference(dict(row, new="UNSAT")), "UNSAT")
        with self.assertRaisesRegex(ValueError, "conflicting"):
            recheck.reference(dict(row, new="UNSAT", expected="SAT"))

    def test_pair_with_two_original_timeouts(self):
        with tempfile.TemporaryDirectory() as tmp:
            data = Path(tmp) / "results.csv"
            data.write_text("model,base,new\nm,TIMEOUT,TIMEOUT\nx,SAT,SAT\n")
            out = Path(tmp) / "out.csv"
            args = ["recheck", tmp, "a", "b", str(data), "--model", "m",
                    "--pair-only", "--repeat", "2", "--output", str(out)]
            with patch("sys.argv", args), patch("recheck.measure", return_value=("SAT", 1.0)):
                recheck.main()
            with out.open() as f:
                rows = list(csv.DictReader(f))
            self.assertEqual([r["model"] for r in rows], ["m"] * 4)
            self.assertEqual([r["variant"] for r in rows], ["base", "new", "new", "base"])
            with patch("sys.argv", args + ["--concurrent"]), patch(
                "recheck.measure", side_effect=[("SAT", 1), ("UNSAT", 1)] * 2
            ):
                with self.assertRaisesRegex(RuntimeError, "inconsistent"):
                    recheck.main()


if __name__ == "__main__":
    unittest.main()
