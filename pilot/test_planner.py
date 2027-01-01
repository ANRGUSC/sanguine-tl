import os
import unittest
from unittest.mock import patch

from planner import check, safety, Graph, BoundedExport
from test_generic import two_phase, illegal_commit


def node(op, left=0, right=0, name=''):
    return dict(op=op, left=left, right=right, name=name)


def completion():
    req = safety()
    req['nodes'] = [node('state', name='safe'), node('eventually'), node('step', name='deliver')]
    req['queries'][0]['fair'] = [dict(id=2, strong=True)]
    return req


class Routing(unittest.TestCase):
    def test_boundary(self):
        m = two_phase(2, 3, True)
        req = safety()
        self.assertEqual(check(m, req)['verdict'], 'violation')
        req['queries'][0]['root'] = 0
        self.assertEqual(check(m, req)['depth'], 0)
        req['queries'][0]['kind'] = 'invariant'
        self.assertEqual(check(m, req)['verdict'], 'violation')
        req = safety()
        req['nodes'] = [node('state', name='bad'), node('eventually'), node('not',1)]
        req['queries'][0]['root'] = 2
        self.assertTrue(illegal_commit(check(m, req)['inputs'], 2, True))
        req['nodes'] = [node('state',name='safe'), node('and',0,0), node('always',1)]
        self.assertEqual(check(m, req)['verdict'], 'violation')

    @patch('field.check', side_effect=AssertionError('root mismatch entered worker'))
    def test_export_roots(self, _):
        table = dict(initial=[0,1], edges=[[],[]], bad=[False,True],
                     depth=0, expanded=0, native=[1], explore_ms=0)
        self.assertEqual(check(BoundedExport(table,None), safety())['verdict'], 'unknown')

    @patch('generic.check', side_effect=AssertionError('unexpected bounded reduction'))
    def test_no_shortcuts(self, _):
        m = two_phase()
        req = completion()
        for op in ('always','eventually'):
            req['nodes'][1]['op'] = op
            for strong in (False,True):
                req['queries'][0]['fair'][0]['strong'] = strong
                self.assertEqual(check(m, req, backend='z3')['verdict'], 'unknown')
        req['queries'][0]['fair'] = []
        self.assertEqual(check(m, req)['verdict'], 'unknown')
        self.assertEqual(check(BoundedExport({},None),completion())['verdict'], 'unknown')
        self.assertEqual(check(BoundedExport({},None),req)['verdict'], 'unknown')
        self.assertEqual(check(Graph([],False),req)['verdict'], 'unknown')

    @unittest.skipUnless(os.getenv('SANGUINE_WORKER'), 'native worker')
    def test_fair_graph(self):
        rows = [dict(truth=[], actions=[dict(name='lose',to=0,truth=[]),
                                        dict(name='deliver',to=1,truth=[2])]),
                dict(truth=[0],actions=[])]
        req = completion()
        g = Graph(rows, True)
        self.assertEqual(check(g,req)['verdict'], 'Verified')
        req['queries'][0]['fair'] = []
        self.assertEqual(check(g,req)['verdict'], 'Violated')
        req['limits'] = dict(product_nodes=0)
        self.assertEqual(check(g,req)['verdict'], 'Inconclusive')

    @unittest.skipUnless(os.getenv('MANYAN') and os.getenv('Z3'), 'live solvers')
    def test_auto(self):
        for fault in (False, True):
            for engine in ('bfs','manyan','z3','auto'):
                r = check(two_phase(4,6,fault), safety(), backend=engine, timeout=30)
                print('COORDINATOR', fault, engine, r, flush=True)
                self.assertEqual(r['verdict'], 'violation' if fault else 'safe_through')
                if fault:
                    self.assertTrue(illegal_commit(r['inputs'],4,True))
