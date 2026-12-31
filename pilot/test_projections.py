"""Contracts for restricted schedule measurements."""
from unittest import TestCase
from unittest.mock import patch

import projections as p


class ScheduleTests(TestCase):
    def test_expected_counts_and_violations(self):
        for build, fault, n, pairs, first in [
                (p.raft, False, 60, 960, None), (p.raft, True, 96, 1536, 6),
                (p.malachite, False, 113, 333, None), (p.malachite, True, 113, 333, 5)]:
            m = build(fault)
            edges, dist = p.transitions(m)
            self.assertEqual((len(dist), len(edges)), (n, pairs))
            self.assertEqual(min((d for s, d in dist.items() if s[-1]), default=None), first)
            r = p.planner.check(m, p.planner.safety(), backend='bfs')
            self.assertEqual(r['verdict'], 'violation' if fault else 'safe_through')
            if fault:
                self.assertEqual(len(r['inputs']), first)
                self.assertEqual(p.generic.replay(m, r['inputs']), r['inputs'])

    def test_missing_solver_omits_median_and_stops(self):
        def fake(model, request, backend, timeout):
            verdict = 'unknown' if backend == 'manyan' else 'safe_through'
            return dict(verdict=verdict, backend=backend)
        with patch('planner.check', side_effect=fake):
            trials = p.benchmark(p.raft(False), 'safe_through', {})
        self.assertEqual(len(trials['manyan']), 1)
        self.assertIsNone(p.summarize(trials['manyan'])['median_ns'])
        self.assertEqual(len(trials['z3']), 4)
        self.assertEqual([x['warmup'] for x in trials['bfs']], [True, False, False, False])
