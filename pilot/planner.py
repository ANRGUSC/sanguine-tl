"""Route a frontend query by semantics first and search cost second."""
from dataclasses import dataclass, replace
from pathlib import Path
import os
import sys
import field
import generic
from terms import Model

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from adapter import bridge


@dataclass(frozen=True)
class Graph:
    rows: list
    complete: bool


@dataclass(frozen=True)
class BoundedExport:
    table: dict
    scratch: Path


def safety():
    return dict(version=bridge.SINGLE, mode='Terminal', initial=[0], limits={},
                nodes=[dict(op='state', name='safe', left=0, right=0),
                       dict(op='always', name='', left=0, right=0)],
                queries=[dict(kind='ltl', root=1, fair=[])])


def unknown(reason):
    return dict(verdict='unknown', reason=reason, backend=None)


def _lower(nodes, root, bindings):
    fuel = 128

    def visit(i):
        nonlocal fuel
        fuel -= 1
        if fuel < 0:
            raise ValueError('expanded property too large')
        n = nodes[i]
        op = n['op']
        if op == 'state':
            return bindings[n['name']]
        if op == 'not':
            return ('eq', visit(n['left']), 0)
        if op in ('and', 'or', 'implies'):
            a, b = visit(n['left']), visit(n['right'])
            if op == 'and':
                return ('pick', a, b, 0)
            return ('pick', a, 1, b) if op == 'or' else ('pick', a, b, 1)
        raise ValueError('not local')

    n = nodes[root]
    if n['op'] == 'always':
        return ('eq', visit(n['left']), 0), 'bounded-invariant'
    if n['op'] == 'not' and nodes[n['left']]['op'] == 'eventually':
        return visit(nodes[n['left']]['left']), 'bounded-exclusion'
    return ('eq', visit(root), 0), 'initial'


class _Stored(bridge.Client):
    def __init__(self, request, rows):
        super().__init__(request, None, None)
        self.table = rows

    def fetch(self, start, count):
        r = self.table[start]
        return [dict(truth=self.truth(r['truth'], 'state'),
                     actions=[dict(self.action(a), to=bridge.uint(a['to']))
                              for a in bridge.array(r['actions'])])]


def check(source, request, *, atoms=None, backend='auto', timeout=10.0, worker=None):
    """Use timeout for compact search. Graph budgets are in request.limits."""
    bridge.validate(request)
    q, = request['queries']
    if set(q) != {'kind','root','fair'} or any(set(f) != {'id','strong'} for f in q['fair']):
        raise ValueError('unsupported query or fairness field')
    if set(request) != {'version','initial','mode','limits','nodes','queries'}:
        raise ValueError('unrecognized request field')
    if type(source) is BoundedExport:
        # Stream rather than constructing millions of Python action dicts.
        # Preserve bounded semantics even when the export has no failures.
        if request != safety() or atoms is not None or backend != 'auto':
            return unknown('bounded protocol export supports only G safe')
        roots = source.table.get('initial')
        if roots != request['initial'] or any(type(i) is not int for i in roots):
            return unknown('initial states disagree')
        report = field.check(worker or os.environ['SANGUINE_WORKER'],
                             'bounded-export', source.table, source.scratch)
        return dict(report, scope='bounded', backend='blood', plan='invariant/reach/G')
    if type(source) is Model:
        if q['fair']:
            return unknown('fairness needs a complete graph')
        if request['initial'] != [0] or request['mode'] != 'Terminal' or request['limits']:
            return unknown('incompatible compact semantics or graph limits')
        if q['kind'] not in ('invariant', 'ltl'):
            return unknown('requires graph')
        generic._validate(source)
        bindings = {'bad': source.bad, 'safe': ('eq', source.bad, 0)}
        if atoms is not None:
            if set(atoms) & set(bindings):
                raise ValueError('reserved predicate name')
            bindings.update(atoms)
        try:
            bad, plan = _lower(request['nodes'], q['root'], bindings)
        except (ValueError, KeyError):
            return unknown('unsupported property or missing atom')
        if q['kind'] == 'invariant':
            plan = 'bounded-invariant'
        depth = 0 if plan == 'initial' else source.depth
        result = generic.check(replace(source, bad=bad, depth=depth), backend, timeout)
        return dict(result, plan=plan, scope='bounded')
    if type(source) is not Graph or backend != 'auto' or atoms is not None:
        raise ValueError('invalid graph or compact-only option')
    if source.complete is not True:
        return unknown('partial graph')
    c = _Stored(request, source.rows)
    limit = c.explore()
    if limit or len(c.rows) != len(source.rows):
        return unknown(limit or 'unreachable rows')
    result, = bridge.run_worker(c, worker or os.environ['SANGUINE_WORKER'])
    plan = 'fair-temporal' if q['fair'] else q['kind']
    return dict(result, plan=plan, scope='complete-graph', backend='blood')


def verify_table(g, tmp):
    """Streaming path for bounded exports. Check only invariant/reach/G."""
    return check(BoundedExport(g, tmp), safety())
