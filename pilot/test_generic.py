"""Differential checks and a bounded two-phase commit coordinator fixture."""
from itertools import product
import os
from unittest import TestCase, mock, skipUnless

import generic
from models import all_of, build, eq, neg, pick
from terms import Model


def two_phase(participants=3, depth=5, fault=False):
    """Votes arrive once. The coordinator can abort or commit after unanimity.

    Events 2*j and 2*j+1 are yes/no from participant j. The last two
    events are abort and commit. Faulty commit ignores the final vote.
    This is a model of the coordinator, without transport or recovery.
    """
    if not 2 <= participants <= 2047:
        raise ValueError("participant count outside fixture bounds")
    votes = [f's{j}' for j in range(participants)]
    decision = f's{participants}'
    updates = []
    for j, vote in enumerate(votes):
        new_vote = pick(eq('i', 2*j), 1, pick(eq('i', 2*j+1), 2, 0))
        updates.append(pick(all_of(neg(decision), neg(vote)), new_vote, vote))
    yes = [eq(v, 1) for v in votes]
    guard = all_of(*yes[:-1] if fault else yes)
    commit = all_of(eq('i', 2*participants+1), guard)
    choice = pick(eq('i', 2*participants), 2, pick(commit, 1, 0))
    updates.append(pick(decision, decision, choice))
    bad = all_of(eq(decision, 1), neg(all_of(*yes)))
    return Model((0,)*(participants+1), tuple(updates), bad, 2*participants+2, depth)


def illegal_commit(inputs, n, fault):
    votes = {}
    for i in inputs:
        if i == 2*n:
            break
        if i == 2*n + 1:
            if all(votes.get(j) == 'yes' for j in range(n-int(fault))):
                return not all(votes.get(j) == 'yes' for j in range(n))
        else:
            votes.setdefault(i//2, 'no' if i%2 else 'yes')
    return False


class GenericTests(TestCase):
    def test_reference_coordinator(self):
        for fault in [False, True]:
            for depth in range(5):
                m = two_phase(2, depth, fault)
                violated = False
                for word in product(range(6), repeat=depth):
                    if illegal_commit(word, 2, fault):
                        violated = True
                        prefix = generic.replay(m, word)
                        self.assertTrue(illegal_commit(prefix, 2, fault))
                    else:
                        with self.assertRaises(ValueError):
                            generic.replay(m, word)
                r = generic.check(m)
                self.assertEqual(r['verdict'], 'violation' if violated else 'safe_through')
                if violated:
                    self.assertTrue(illegal_commit(r['inputs'], 2, fault))

    def test_simultaneous_update_and_depth(self):
        m = Model((0, 1), ('s1', 's0'), ('eq', 's0', 's1'), 1, 50)
        r = generic.check(m, 'bfs')
        self.assertEqual(r['verdict'], 'safe_through')
        self.assertEqual(r['attempts'][0]['states'], 2)
        for depth in [0, 1, 2]:
            m = Model((0,), (('add', 's0', 1),), ('eq', 's0', 2), 2, depth)
            self.assertEqual(generic.check(m)['verdict'],
                             'violation' if depth == 2 else 'safe_through')
        self.assertEqual(generic.check(Model((2,), ('s0',), 's0', 1, 0))['verdict'],
                         'violation')

    def test_existing_models(self):
        for family in ('raft', 'reno', 'ring'):
            for fault in (False, True):
                m = build(family, 8, 5, fault)
                r = generic.check(m, 'bfs')
                self.assertEqual(r['verdict'], 'violation' if fault else 'safe_through')

    def test_probe_miss_is_not_proof(self):
        m = Model((0,), ('i',), ('eq', 's0', 511), 512, 2)
        with mock.patch('generic._solve', side_effect=OSError('unavailable')):
            r = generic.check(m)
        self.assertEqual(r['attempts'][0]['status'], 'no witness')
        self.assertEqual(r['verdict'], 'violation')
        self.assertEqual(r['inputs'], [511])

    def test_probe_completeness(self):
        small = Model((0,), (0,), 's0', 16, 15)
        r = generic.check(small)
        self.assertEqual(r['verdict'], 'safe_through')
        self.assertTrue(r['attempts'][0]['exhausted'])
        # Exactly 4096 transitions by depth 128. First violation at 129.
        late = Model((0,), (('add', 's0', 1),), ('eq', 's0', 129), 32, 129)
        with mock.patch('generic._solve', side_effect=OSError('unavailable')):
            r = generic.check(late)
        self.assertEqual(r['attempts'][0]['status'], 'no witness')
        self.assertEqual(r['attempts'][0]['transitions'], 4096)
        self.assertEqual((r['verdict'], len(r['inputs'])), ('violation', 129))

    def test_invalid_requests(self):
        m = two_phase()
        with self.assertRaises(TypeError):
            generic.check(m, fairness=['weak'])
        for kwargs in [dict(timeout=float('nan')), dict(timeout=0), dict(backend='foo')]:
            with self.assertRaises(ValueError):
                generic.check(m, **kwargs)
        for invalid in [Model((0,), (True,), 0, 1, 1), Model((0,), ('i',), 0, True, 1),
                        Model((0,), (['add', 1, 2],), 0, 2, 1),
                        Model((0,), ('s99',), 0, 1, 0)]:
            with self.assertRaises(ValueError):
                generic.check(invalid)

    def test_invalid_evidence_and_caps(self):
        for path in [[], [1], [True], [8], [-1], [0, 2, 7, 99], [0]*6]:
            with mock.patch('solvers.z3', return_value=path):
                self.assertEqual(generic.check(two_phase(fault=True), 'z3')['verdict'],
                                 'unknown')
        with mock.patch('generic.MAX_STATES', 1):
            self.assertEqual(generic.check(two_phase(), 'bfs')['verdict'], 'unknown')
        self.assertEqual(generic.check(two_phase(), timeout=1e-30)['verdict'], 'unknown')

    @skipUnless(os.getenv('MANYAN') and os.getenv('Z3'), 'live solvers not configured')
    def test_live_solvers(self):
        for backend in ('manyan', 'z3', 'auto'):
            for fault in (False, True):
                m = two_phase(4, 6, fault)
                r = generic.check(m, backend)
                self.assertEqual(r['verdict'], 'violation' if fault else 'safe_through', r)
                if backend != 'auto':
                    self.assertEqual(r['backend'], backend)
                else:
                    self.assertEqual(r['attempts'][0]['backend'], 'probe')
                if fault:
                    self.assertTrue(illegal_commit(r['inputs'], 4, fault))
