import unittest

from check_split import phase_cases


class BitCasesTest(unittest.TestCase):
    cnf = b"c 60 -> 3\nc 62 -> 1\np cnf 3 2\n1 2 0\n-3 0\n"

    def test_all_polarities_keep_original_clauses(self):
        trials = list(phase_cases(self.cnf, [60, 62], exhaustive=True))
        self.assertEqual([u for u, _ in trials], [[-3, -1], [3, -1], [-3, 1], [3, 1]])
        for (a, b), data in trials:
            self.assertEqual(data, f"p cnf 3 4\n{a} 0\n{b} 0\n1 2 0\n-3 0\n".encode())

    def test_missing_or_duplicate_mapping_fails_closed(self):
        for hints in ([], [64], [60, 60], [60, 64]):
            with self.subTest(hints=hints), self.assertRaises(ValueError):
                list(phase_cases(self.cnf, hints, exhaustive=True))

    def test_existing_phase_cover(self):
        self.assertEqual([u for u, _ in phase_cases(self.cnf, [60, 62])],
                         [[3], [1], [-3, -1]])
