import os
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import profile_sample


class SampleProfileTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.output = self.root / "sample.profdata"
        self.output.write_bytes(b"previous")
        self.cases = self.enterContext(
            patch("profile_sample.cases", return_value=[("one.aig", "UNSAT")])
        )

    def collect(self):
        profile_sample.collect(self.root, "ric3", self.output, "llvm-profdata", 1)

    def test_only_fresh_profiles_from_development_sample(self):
        def train(binary, path, limit):
            self.assertEqual(path, self.root / "bitlevel/safety/one.aig")
            self.assertEqual(limit, 60)
            Path(os.environ["LLVM_PROFILE_FILE"].replace("%p", "42")).write_bytes(b"fresh")
            return "UNSAT", 1.0

        def merge(command, check):
            self.assertTrue(check)
            self.assertEqual(command[:3], ["llvm-profdata", "merge", "-o"])
            self.assertEqual([p.read_bytes() for p in command[4:]], [b"fresh"])
            command[3].write_bytes(b"merged")

        (self.root / "old.profraw").write_bytes(b"stale")
        with (
            patch.dict(os.environ, LLVM_PROFILE_FILE="prior"),
            patch("profile_sample.measure", side_effect=train),
            patch("profile_sample.subprocess.run", side_effect=merge),
        ):
            self.collect()
            self.assertEqual(os.environ["LLVM_PROFILE_FILE"], "prior")
        self.cases.assert_called_once_with(self.root, "sample")
        self.assertEqual(self.output.read_bytes(), b"merged")

    def test_failed_training_keeps_previous_profile(self):
        for result in ("SAT", "TIMEOUT", "UNSAT"):
            with (
                self.subTest(result=result),
                patch("profile_sample.measure", return_value=(result, 1.0)),
                patch("profile_sample.subprocess.run") as merge,
            ):
                with self.assertRaises(ValueError):
                    self.collect()  # Even the correct verdict needs a raw profile.
                merge.assert_not_called()
                self.assertEqual(self.output.read_bytes(), b"previous")
