import csv
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import hwmcc25


class AdaptiveTest(unittest.TestCase):
    def test_options_follow_variant_when_order_reverses(self):
        with tempfile.TemporaryDirectory() as tmp:
            output = Path(tmp) / "times.csv"
            args = ["hwmcc25", "run", tmp, "solver", "solver", "--compare-adaptive",
                    "--output", str(output), "--repeat", "2"]
            with (patch("sys.argv", args), patch("hwmcc25.cases", return_value=[("a", "UNSAT")]),
                  patch("hwmcc25.measure", return_value=("UNSAT", 1.0)) as measure,
                  patch("builtins.print")):
                hwmcc25.main()
            off = ("--adaptive", "false")
            self.assertEqual([c.args[3] for c in measure.call_args_list], [off, (), (), off])
            with output.open() as f:
                self.assertEqual([r["base_flags"] for r in csv.DictReader(f)], ["--adaptive false"] * 2)

    def test_rejects_different_binaries(self):
        args = ["hwmcc25", "run", ".", "a", "b", "--compare-adaptive"]
        with (patch("sys.argv", args), patch("hwmcc25.cases", return_value=[]),
              patch("sys.stderr"), self.assertRaises(SystemExit)):
            hwmcc25.main()
