"""Restricted schedules from SRTL integration/symbolic/direct/{raft,malachite}.

Only the scalar Rust projections serve as differential oracles here. The
real actor and driver exporters in scale.py exercise different schedules.
"""
from collections import deque
import hashlib
import json
import os
from pathlib import Path
from statistics import median
import subprocess
import tempfile
import time

import generic
from models import add, all_of, eq, lt, neg, pick
import planner
from terms import Model

PIN = "e6d83b64e4f4c5cafd7e2cd5a46ccf127bbbfcdf"
ENGINES = ("bfs", "manyan", "z3", "auto")


def any_of(*items):
    out = 0
    for item in items:
        out = pick(item, 1, out)
    return out


def raft(fault):
    # Two candidates in term one. Inapplicable choices stutter.
    c, event = ('mod', 'i', 2), ('div', 'i', 2)
    p = pick(eq(c, 0), 's0', 's1')
    fresh = all_of(lt('s0', 7), lt('s1', 7))
    grant = all_of(fresh, any_of(eq('s2', 0), eq('s2', add(c, 1)), int(fault)))
    later = pick(all_of(lt(4, p), lt(p, 10), eq(add(event, 2), p)), add(p, 1), p)
    vote = pick(all_of(any_of(eq(p, 2), eq(p, 3)), eq(event, 2)),
                pick(eq(p, 2), 5, 4), later)
    request = pick(all_of(eq(p, 1), eq(event, 1)), pick(grant, 2, 3), vote)
    timeout = pick(all_of(eq(p, 0), eq(event, 0)), 1, request)
    nxt = pick(eq('s3', 0), timeout, p)
    a, b = (pick(eq(c, j), nxt, f's{j}') for j in range(2))
    voted = pick(all_of(eq(p, 1), eq(nxt, 2)), add(c, 1), 's2')
    bad = all_of(lt(4, a), lt(4, b))
    return Model((0,)*4, (a, b, voted, bad), 's3', 16, 12)


def malachite(fault):
    # One positive round, three receivers, silent fourth validator.
    start = eq('s3', 0)
    value = pick(start, add(('mod', 'i', 2), 1), 's3')
    stages = ('s0', 's1', 's2')
    proposals = all_of(*(lt(0, s) for s in stages))
    prevotes = all_of(*(lt(2, s) for s in stages))
    stop = pick(prevotes, 5, pick(proposals, 3, 1))
    nxt = []
    for j, s in enumerate(stages):
        advance = all_of(eq('i', j), lt(s, stop))
        enabled = any_of(start, advance) if j == 0 else all_of(neg(start), advance)
        nxt.append(pick(enabled, add(s, 1), s))
    locks = [pick(all_of(lt(2, s), int(not fault)), value, 0) for s in nxt]
    decisions = [pick(eq(s, 5), value, 0) for s in nxt]
    unlocked = any_of(*(all_of(lt(2, s), neg(eq(x, value))) for s, x in zip(nxt, locks)))
    conflict = any_of(*(all_of(d, e, neg(eq(d, e))) for j, d in enumerate(decisions)
                         for e in decisions[j+1:]))
    voted = all_of(*(lt(2, s) for s in nxt))
    updates = (*nxt, value, voted, *locks, *decisions, any_of(unlocked, conflict))
    return Model((0,)*12, updates, 's11', 3, 15)


def transitions(m):
    """All reachable state/action pairs through the requested horizon."""
    dist = {m.initial: 0}
    queue, edges = deque([m.initial]), {}
    while queue:
        state = queue.popleft()
        if dist[state] == m.depth:
            continue
        for action in range(m.choices):
            nxt = generic._step(m, state, action)
            edges[state, action] = nxt
            if nxt not in dist:
                dist[nxt] = dist[state] + 1
                queue.append(nxt)
    return edges, dist


ORACLE = """
use std::io::{self, BufRead};
fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut nums = line.split_whitespace().map(|x| x.parse::<u64>().unwrap());
        let state = std::array::from_fn(|_| nums.next().unwrap());
        let next = step(state, nums.next().unwrap());
        assert!(nums.next().is_none());
        for word in next { print!("{} ", word); }
        println!();
    }
}
"""


def rust_edges(path, fault, edges):
    source = path.read_text()
    marker = "let mutant = 0u64;"
    if source.count(marker) != 1:
        raise ValueError("unexpected control source")
    if fault:
        source = source.replace(marker, "let mutant = 1u64;")
    data = ''.join(' '.join(map(str, (*s, a))) + '\n' for s, a in edges)
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / "oracle.rs"
        exe = Path(tmp) / "oracle"
        src.write_text(source + ORACLE)
        subprocess.run(["rustc", "--edition=2021", src, "-o", exe], check=True)
        rows = subprocess.check_output([exe], input=data, text=True).splitlines()
    native = {k: tuple(map(int, row.split())) for k, row in zip(edges, rows, strict=True)}
    if native != edges:
        raise ValueError("Rust/compact transition mismatch")
    return native


def benchmark(m, expected, native):
    trials = {engine: [] for engine in ENGINES}
    request = planner.safety()
    for rep in range(4):
        for engine in ENGINES[rep:] + ENGINES[:rep]:
            bucket = trials[engine]
            if bucket and bucket[-1]['verdict'] == 'unknown':
                continue
            start = time.perf_counter_ns()
            r = planner.check(m, request, backend=engine, timeout=8)
            ns = time.perf_counter_ns() - start
            if r['verdict'] != 'unknown':
                if r['verdict'] != expected:
                    raise ValueError("incorrect verdict")
                if expected == 'violation' and native is not None:
                    s = m.initial
                    for a in r['inputs']:
                        s = native[s, a]
                    if not s[-1]:
                        raise ValueError("witness failed Rust replay")
            elif engine == "bfs":
                raise ValueError("reference BFS incomplete")
            bucket.append(dict(ns=ns, warmup=(rep == 0), **r))
    return trials


def summarize(samples):
    misses = sum(r['verdict'] == 'unknown' for r in samples)
    ns = None if misses or len(samples) != 4 else median(r['ns'] for r in samples[1:])
    return dict(median_ns=ns, unknown=misses, backend=[r['backend'] for r in samples])


def main():
    src = Path(os.environ["SRTL_ROOT"]).resolve()
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=src, text=True).strip()
    if head != PIN:
        raise ValueError('wrong SRTL revision')
    folder = src / 'integration/symbolic/direct'
    subprocess.run(["git", "diff", "--exit-code", "HEAD", "--", str(folder)], cwd=src, check=True)
    report = dict(srtl=head, warmups=1, trials=3, timeout_seconds=8, results=[])
    for model in (raft, malachite):
        name = model.__name__
        path = folder / name / 'step.rs'
        for fault in (False, True):
            m = model(fault)
            edges, dist = transitions(m)
            native = rust_edges(path, fault, edges)
            earliest = min((d for s, d in dist.items() if s[-1]), default=None)
            if earliest != ((6 if name == 'raft' else 5) if fault else None):
                raise ValueError('unexpected earliest violation')
            expected = 'violation' if fault else 'safe_through'
            trials = benchmark(m, expected, native)
            summary = dict(name=name, fault=fault, states=len(dist), transitions=len(edges),
                           depth=m.depth, earliest=earliest, expected=expected, query="G safe",
                           sha256=hashlib.sha256(path.read_bytes()).hexdigest())
            for engine, samples in trials.items():
                summary[engine] = summarize(samples)
            print("PROJECTION", json.dumps(summary), flush=True)
            print("SAMPLE", json.dumps(dict(**summary, raw=trials),separators=(',',':')), flush=True)
            report['results'].append(dict(**summary, raw=trials))
            Path("pilot-projections.json").write_text(json.dumps(report, indent=2) + '\n')


if __name__ == "__main__":
    main()
