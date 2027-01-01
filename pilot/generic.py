"""Finite-horizon safety for a total terms.Model, without any fairness.

The reference BFS and witness interpreter run in Python. Solvers see only
the existing TLA+ and SMT-LIB encodings. Unknown is never a proof.
"""
from collections import deque
import math
import operator
import os
import subprocess
import time

import solvers
from terms import LIMIT, Model


OPS = {'eq': operator.eq, 'lt': operator.lt, 'add': operator.add,
       'mul': operator.mul, 'div': operator.floordiv, 'mod': operator.mod}
MAX_STATES = 500_000


def _validate(m):
    # Immutable exact types matter. In particular bool is an int subclass
    # but has a different textual encoding. Check syntax even at depth zero.
    if (type(m) is not Model or type(m.initial) is not tuple or
            type(m.updates) is not tuple or type(m.choices) is not int or
            type(m.depth) is not int):
        raise ValueError("expected a closed integer tuple model")
    names = {f's{i}' for i in range(len(m.initial))}

    def visit(e):
        if type(e) is int and 0 <= e <= LIMIT:
            return
        if type(e) is str and e in names:
            return
        if type(e) is not tuple or not e or type(e[0]) is not str:
            raise ValueError("invalid term")
        op = e[0]
        if op not in OPS and op != 'pick' or len(e) != (4 if op == 'pick' else 3):
            raise ValueError("invalid operator or arity")
        if op in ('div', 'mod') and (type(e[2]) is not int or e[2] <= 0):
            raise ValueError("expected positive constant divisor")
        for child in e[1:]:
            visit(child)

    visit(m.bad)
    names.add('i')
    for e in m.updates:
        visit(e)
    m.__post_init__()  # inclusive interval checks, including conditional arms


def _value(e, state, action=None):
    if type(e) is int:
        return e
    if type(e) is str:
        return action if e == 'i' else state[int(e[1:])]
    a = _value(e[1], state, action)
    if e[0] == 'pick':
        return _value(e[2] if a else e[3], state, action)
    return int(OPS[e[0]](a, _value(e[2], state, action)))


def _step(m, state, action):
    return tuple(_value(e, state, action) for e in m.updates)


def replay(model, inputs):
    """Check the entire input domain first, then return the first bad prefix."""
    _validate(model)
    if (type(inputs) not in (list, tuple) or len(inputs) > model.depth or
            any(type(i) is not int or not 0 <= i < model.choices for i in inputs)):
        raise ValueError("invalid witness")
    state = model.initial
    if _value(model.bad, state):
        return []
    for n, i in enumerate(inputs, 1):
        state = _step(model, state, i)
        if _value(model.bad, state):
            return list(inputs[:n])
    raise ValueError("witness does not violate predicate")


def _bfs(m, stop, stats, probe):
    # First visit is shallowest. From an identical tuple the remaining
    # transitions and predicate are independent of the path taken.
    todo = deque([(m.initial, 0)])
    parent = {m.initial: None}
    # For modest alphabets actually try the full search. Exhaustion is
    # conclusive only if every reachable input edge fits the work budget.
    exhaustive = probe and m.choices <= 32
    restricted = probe and not exhaustive
    width = min(m.choices, 8) if restricted else m.choices
    depth = min(m.depth, 4) if restricted else m.depth
    stats.update(states=1, transitions=0)
    while todo:
        state, level = todo.popleft()
        if level == depth:
            break
        for i in range(width):
            if exhaustive and stats['transitions'] >= 4096:
                return None  # no witness, still incomplete
            if time.monotonic() >= stop:
                raise TimeoutError("search deadline")
            nxt = _step(m, state, i)
            stats['transitions'] += 1
            if nxt in parent:
                continue
            if len(parent) >= MAX_STATES:
                raise ValueError("state cap")
            parent[nxt] = state, i
            stats['states'] += 1
            if _value(m.bad, nxt):
                path = []
                while nxt != m.initial:
                    nxt, index = parent[nxt]
                    path.append(index)
                return path[::-1]
            todo.append((nxt, level + 1))
    if exhaustive:
        stats['exhausted'] = True
    return None


def _solve(m, engine, stop):
    def run(tool, args, **kwargs):
        remaining = stop - time.monotonic()
        if remaining <= 0:
            raise TimeoutError("solver deadline")
        result = subprocess.run([os.getenv(tool.upper(), tool), *args],
                                text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, timeout=remaining, **kwargs)
        if result.returncode and not (tool == 'manyan' and result.returncode == 12):
            raise ValueError(f'{tool} exit {result.returncode}')
        return result

    return {'manyan': solvers.manyan, 'z3': solvers.z3}[engine](m, run)


def check(model, backend='auto', timeout=10.0):
    """Bounded universal safety. No temporal formula or fairness is accepted."""
    if (backend not in ('auto', 'bfs', 'manyan', 'z3') or
            type(timeout) not in (float, int) or not math.isfinite(timeout) or timeout <= 0):
        raise ValueError("invalid backend or timeout")
    deadline = time.monotonic() + timeout
    _validate(model)
    attempts = []
    # A worst-case branching estimate, not a prediction of reachable size.
    # A partial probe never certifies safety.
    if backend != 'auto':
        engines, reason = (backend,), 'requested'
    elif model.choices ** model.depth > 100_000:
        engines, reason = ('probe', 'manyan', 'z3', 'bfs'), 'wide input tree'
    else:
        engines, reason = ('bfs', 'manyan', 'z3'), 'small input tree'

    def result(verdict, engine, path):
        return dict(verdict=verdict, depth=model.depth, backend=engine, inputs=path,
                    reason=reason, attempts=attempts)

    initial_bad = bool(_value(model.bad, model.initial))
    if time.monotonic() >= deadline:
        return result('unknown', None, [])
    if initial_bad or model.depth == 0:
        return result('violation' if initial_bad else 'safe_through', 'initial', [])
    for index, engine in enumerate(engines):
        start = time.monotonic()
        if start >= deadline:
            break
        stop = deadline if index == len(engines) - 1 else start + .7 * (deadline - start)
        info = dict(backend=engine)
        attempts.append(info)
        try:
            if engine in ('bfs', 'probe'):
                path = _bfs(model, stop, info, engine == 'probe')
                if engine == 'probe' and path is None and not info.get('exhausted'):
                    info['status'] = 'no witness'
                    continue
            else:
                path = _solve(model, engine, stop)
            if path is not None:
                path = replay(model, path)
            if time.monotonic() >= deadline:
                raise TimeoutError("shared deadline")
            verdict = 'safe_through' if path is None else 'violation'
            info['status'] = verdict
            return result(verdict, 'bfs' if engine == 'probe' else engine, path or [])
        except (OSError, ValueError, KeyError, IndexError, TypeError, subprocess.TimeoutExpired) as exc:
            info.update(status='unknown', error=str(exc)[:250])
        finally:
            info['elapsed_ms'] = (time.monotonic() - start) * 1000
    return result('unknown', None, [])
