"""Bounded safety dispatcher. Temporal formulas stay in the native graph engine."""
import argparse
import json
import math
import os
import subprocess
import time

from models import build
import solvers


def order(name, choices, depth):
    # Cost prior for the three supported families. No dependence on fault labels.
    wide = depth > 1 and (choices >= 512 or
                         (name == 'ring' and depth >= 4 and choices >= 12))
    if not wide:
        return ('bfs', 'manyan', 'z3'), 'short horizon or small input domain'
    return ('probe', 'manyan', 'z3', 'bfs'), 'wide domain or growing FIFO history'


def check(model, choices, depth, fault=False, backend='auto', timeout=10.0):
    if (model not in ('raft', 'reno', 'ring') or type(fault) is not bool or
            type(choices) is not int or not 1 <= choices <= 4096 or
            type(depth) is not int or not 0 <= depth <= 256 or
            backend not in ('auto', 'bfs', 'manyan', 'z3') or
            not math.isfinite(timeout) or timeout <= 0):
        raise ValueError('invalid bounded safety request')
    deadline = time.monotonic() + timeout
    attempts = []
    engines, reason = order(model, choices, depth)
    if backend != 'auto':
        engines, reason = (backend,), 'requested'
    args = [model, str(int(fault)), str(choices), str(depth)]
    encoded = None

    def run(tool, params, **options):
        left = stop - time.monotonic()
        if left <= 0:
            raise TimeoutError('deadline')
        cmd = [os.getenv(tool.upper(), tool), *params]
        start = time.monotonic()
        p = subprocess.run(cmd, timeout=left, text=True, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, **options)
        info['calls'].append([tool, round((time.monotonic()-start)*1000, 3)])
        if p.returncode != 0 and not (tool == 'manyan' and p.returncode == 12):
            raise ValueError(f'{tool} exit {p.returncode}: {p.stdout[:200]}')
        return p

    def native(action, path=()):
        return run('compact', [*args, action, *map(str, path)]).stdout.strip()

    def result(verdict, engine, inputs):
        return dict(verdict=verdict, depth=depth, backend=engine, inputs=inputs,
                    reason=reason, attempts=attempts)

    for index, engine in enumerate(engines):
        now = time.monotonic()
        if now >= deadline:
            break
        stop = deadline if index == len(engines)-1 else now + .7*(deadline-now)
        info = dict(backend=engine, calls=[])
        attempts.append(info)
        try:
            if engine == 'probe':
                # All supported models use choices only to bound inputs.
                # A smaller alphabet can refute, never certify, the full query.
                limited = [model, str(int(fault)), str(min(8, choices)), str(min(4, depth)), 'bfs']
                response = run('compact', limited).stdout.split()
                if response[:1] != ['violation']:
                    info['status'] = 'no witness'
                    continue
                path = list(map(int, response[1:]))
            elif engine == 'bfs':
                response = native('bfs').split()
                if response == ['safe_through']:
                    path = None
                elif response[:1] == ['violation']:
                    path = list(map(int, response[1:]))
                else:
                    raise ValueError('native search incomplete')
            else:
                if encoded is None:
                    encoded = build(model, choices, depth, fault)
                path = {'z3': solvers.z3, 'manyan': solvers.manyan}[engine](encoded, run)
            if path is not None:
                if len(path) > depth or any(not 0 <= i < choices for i in path):
                    raise ValueError('invalid witness')
                replay = native('replay', path).split()
                if replay[:1] != ['violation'] or not 1 <= len(replay) <= len(path)+1:
                    raise ValueError('replay failed')
                short = list(map(int, replay[1:]))
                if short != path[:len(short)]:
                    raise ValueError('replay changed inputs')
                path = short
            if time.monotonic() > deadline:
                raise TimeoutError('deadline')
            return result('safe_through' if path is None else 'violation', 'bfs' if engine == 'probe' else engine, path or [])
        except (OSError, ValueError, KeyError, IndexError, TypeError, subprocess.TimeoutExpired) as exc:
            info['error'] = str(exc)[:300]
    return result('unknown', None, [])


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('model')
    cli.add_argument('choices', type=int)
    cli.add_argument('depth', type=int)
    cli.add_argument('--fault', action='store_true')
    cli.add_argument('--backend', default='auto')
    cli.add_argument('--timeout', type=float, default=10)
    answer = check(**vars(cli.parse_args()))
    print(json.dumps(answer))
    raise SystemExit({'safe_through': 0, 'violation': 1, 'unknown': 2}[answer['verdict']])
