import hashlib
import tempfile
import unittest
from pathlib import Path

from routes import classify, collect, report


class RouteTest(unittest.TestCase):
    def test_slot_projection_needs_a_checked_induction(self):
        message = "proved an ordered pool of 4 transaction slots by 3-step induction"
        log = "[13:42:07 INFO] IC3 projecting 4 transaction slots with 14 local bits\n"
        self.assertEqual(classify(log), ("unclassified", ""))
        self.assertEqual(classify(log + f"[13:42:11 INFO] IC3 {message}\n"),
                         ("slot invariant", message))

    def test_partial_work_is_not_a_completion(self):
        self.assertEqual(classify(
            "[09:02:33 INFO] IC3 proved 20 simultaneous register equalities\n"
            "[09:02:34 INFO] IC3 checking prop 0 at bound 6\n"
            "[09:02:34 INFO] IC3 found a counterexample for prop 0 at depth 6\n"
        ), ("unclassified", ""))

    def test_select_the_specific_result_when_two_messages_apply(self):
        message = "replayed a symbolic suffix after 65 initialization steps"
        log = (f"[11:17:02 INFO] IC3 {message}\n"
               "[11:17:02 INFO] IC3 replayed a concrete trace at depth 69 before preprocessing\n")
        self.assertEqual(classify(log), ("symbolic suffix", message))

        message = "closed 10 control states over 8 stored words"
        log = (f"[12:27:01 INFO] IC3 {message}\n"
               "[12:27:01 INFO] IC3 proved a strengthened invariant\n")
        self.assertEqual(classify(log), ("control states", message))

        message = "proved a ternary cover of 1404 cubes"
        log = (f"[12:27:01 INFO] IC3 {message}\n"
               "[12:27:01 INFO] IC3 proved a strengthened invariant\n")
        self.assertEqual(classify(log), ("ternary cover", message))

    def test_certificate_producer_takes_priority_over_nested_search(self):
        for route, message in [
                ("frame propagation", "closed frames by propagation at level 12"),
                ("frame blocking", "closed frames during blocking at level 9"),
                ("obligation trace", "reached the initial frame through obligations at depth 7"),
                ("reset projection", "proved reset projection with 48 exceptions"),
                ("reset closure", "proved reset closure with 0 exceptions")]:
            with self.subTest(route=route):
                log = ("[09:02:32 INFO] IC3 search found a concrete trace at depth 12\n"
                       f"[09:02:33 INFO] IC3 {message}\n"
                       "[09:02:34 INFO] IC3 proved a strengthened invariant\n")
                self.assertEqual(classify(log), (route, message))

    def test_replay_must_match_verdict_and_certificate(self):
        rows = [{"model": "a.aig", "new": "SAT"}, {"model": "b.aig", "new": "TIMEOUT"}]
        digest = hashlib.sha256(b"trace").hexdigest()
        certificates = {"a.aig": {"sha256": digest}}
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            message = "replayed a paired clock path at depth 31"
            (root / "a.log").write_text(f"[09:02:33 INFO] IC3 {message}\nSAT(p0)\n")
            (root / "a.cex").write_bytes(b"trace")
            self.assertEqual(list(collect(rows, certificates, root)),
                             [("a.aig", digest, "paired path", message)])
            (root / "a.log").write_text("UNSAT(p0)\n")
            with self.assertRaisesRegex(ValueError, "inconsistent replay"):
                list(collect(rows, certificates, root))
            (root / "a.cex").write_bytes(b"different")
            with self.assertRaisesRegex(ValueError, "certificate differs"):
                list(collect(rows, certificates, root))
        with self.assertRaisesRegex(ValueError, "expected exactly"):
            report(rows, certificates, {})
        with self.assertRaisesRegex(ValueError, "inconsistent route"):
            report(rows, certificates, {"a.aig": {
                "sha256": digest, "route": "paired proof", "message": message,
            }})


if __name__ == "__main__":
    unittest.main()
