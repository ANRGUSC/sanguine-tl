import unittest
from types import SimpleNamespace
from unittest.mock import patch

from dispatch import check
from generate import generate, TARGET
from models import build
from terms import Model, LIMIT
from solvers import z3, manyan


def reply(text):
    return SimpleNamespace(stdout=text, returncode=0)


class Safety(unittest.TestCase):
    def test_fresh_source(self):
        self.assertEqual(TARGET.read_text(), generate())

    def test_validation(self):
        for e in [('div', 's0', 0), ('mod', 's0', 'i'), ('add', LIMIT, 1)]:
            with self.assertRaises(ValueError):
                Model((0,), (e,), 's0', 2, 1)
        with self.assertRaises(KeyError):
            Model((0,), ('s0',), 'i', 2, 1)
        for n, k in [(0, 1), (4097, 1), (3, -1), (3, 257)]:
            with self.assertRaises(ValueError):
                check('raft', n, k)

    @patch('dispatch.subprocess.run')
    def test_missing_solvers_fall_back(self, run):
        run.side_effect = [reply("safe_through"), FileNotFoundError(), FileNotFoundError(), reply('safe_through')]
        result = check('raft', 4096, 4)
        self.assertEqual(result['backend'], 'bfs')
        self.assertEqual(len(result['attempts']), 4)

    @patch('dispatch.subprocess.run', side_effect=FileNotFoundError())
    def test_all_missing(self, run):
        self.assertEqual(check('raft', 4096, 4)['verdict'], 'unknown')

    @patch('dispatch.subprocess.run')
    def test_initial_failure(self, run):
        run.side_effect = [reply('sat'), reply('violation')]
        self.assertEqual(check('raft', 1, 0, backend='z3')['verdict'], 'violation')
        self.assertEqual(run.call_count, 2)

    @patch('dispatch.subprocess.run')
    def test_bad_witness(self, run):
        run.side_effect = [reply('sat'), reply('sat\n((i_0 #x0000000000000004))'), reply('unknown')]
        self.assertEqual(check('raft', 16, 1, backend='z3')['verdict'], 'unknown')
        run.side_effect = [reply('violation 4 1'), reply('violation 3')]
        self.assertEqual(check('raft', 16, 2, backend='bfs')['verdict'], 'unknown')

    def test_reject_unknown(self):
        for engine in (z3, manyan):
            with self.assertRaises(ValueError):
                engine(build('ring', 4, 5, False), lambda *a, **kw: reply('unknown'))

    def test_terms_include_initial_and_final(self):
        def solve(tool, args, input):
            for k in range(5):
                self.assertIn(f'(distinct s3_{k} ', input)
            return reply('unsat')
        self.assertIsNone(z3(build('raft', 8, 4, False), solve))

    @patch('dispatch.subprocess.run')
    def test_probe_never_certifies(self, run):
        run.side_effect = [reply('safe_through'), FileNotFoundError(), FileNotFoundError(), reply('unknown')]
        self.assertEqual(check('ring', 16, 5)['verdict'], 'unknown')
        run.side_effect = [reply('violation 4'), reply('violation 4')]
        found = check('raft', 4096, 4, True)
        self.assertEqual(found['inputs'], [4])
        self.assertEqual(run.call_args.args[0][3:6], ['4096','4','replay'])
