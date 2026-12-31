import sys
import unittest

from benchmark import sample


class RunnerTests(unittest.TestCase):
    def test_child(self):
        row = sample([sys.executable, "-c", "print('ok rust 1')"], "rust", 1)
        self.assertEqual(row["states"], 1)
        self.assertGreater(row["wall_ns"], 0)
        self.assertGreater(row["peak_kib"], 0)

    def test_reject_mismatch(self):
        for reply in ["ok rust 2", "ok sanguine 1", "failed rust 1", ""]:
            with self.assertRaises(RuntimeError):
                sample([sys.executable, "-c", f"print({reply!r})"], "rust", 1)

    def test_reject_failed_child(self):
        with self.assertRaises(RuntimeError):
            sample([sys.executable, "-c", "print('ok rust 1');exit(1)"], "rust", 1)
