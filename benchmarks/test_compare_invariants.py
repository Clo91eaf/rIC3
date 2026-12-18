import itertools
import unittest

from compare_invariants import comparison


def proof(gates, bad, latch=b"4 2 4", label=b"l0 = 4"):
    header = f"aag {2 + len(gates)} 1 1 0 {len(gates)} 1".encode()
    return b"\n".join([header, b"2", latch, str(bad).encode(), *gates, label])


def differences(left, right):
    size, clauses, queries = comparison(left, right)
    results = []
    for x, y in queries:
        cnf = clauses + [(x,), (y,)]
        results.append(any(
            all(any(values[abs(lit) - 1] == (lit > 0) for lit in clause) for clause in cnf)
            for values in itertools.product([False, True], repeat=size)
        ))
    return results


class CompareInvariants(unittest.TestCase):
    def test_shared_prefix_and_reordered_tail(self):
        a = proof([b"6 4 2", b"8 6 4"], 9)
        b = proof([b"6 4 2", b"8 6 2", b"10 8 8"], 11)
        self.assertEqual(differences(a, b), [False, False])
        self.assertEqual(differences(b, a), [False, False])

    def test_both_directions_and_same_gate_id_in_different_tails(self):
        a = proof([b"6 4 2"], 6)
        b = proof([b"6 5 2"], 6)
        self.assertEqual(differences(a, b), [True, True])
        self.assertEqual(differences(a, proof([], 2)), [False, True])
        self.assertEqual(differences(proof([], 1), b), [True, False])
        self.assertEqual(differences(proof([], 0), b), [False, True])

    def test_reject_different_state_mappings_and_drivers(self):
        a = proof([], 2)
        for b in (proof([], 2, label=b"l0 = 6"), proof([], 2, latch=b"4 2 0")):
            with self.assertRaises(ValueError):
                comparison(a, b)
        a = proof([b"6 4 2"], 2, latch=b"4 6")
        b = proof([b"6 4 3"], 2, latch=b"4 6")
        with self.assertRaises(ValueError):
            comparison(a, b)
