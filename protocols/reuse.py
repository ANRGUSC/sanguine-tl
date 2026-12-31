"""Compare graph operators against Rust CTL and local-view reference sets."""
import json
import statistics
import subprocess
import tempfile
from pathlib import Path

from run import BASE, BLOOD, GRAPH, RUST, build, read_report, require, run


def reference(rows, fact):
    cols = list(zip(*rows))
    false = {i for i, x in enumerate(fact) if not x}

    def expand(col, worlds):
        possible = {col[i] for i in worlds}
        return {i for i, obs in enumerate(col) if obs in possible}

    everyone = set().union(*(expand(col, false) for col in cols))
    bad = everyone
    while True:
        more = set().union(*(expand(col, bad) for col in cols))
        if more == bad:
            break
        bad = more
    for excluded in (expand(cols[0], false), everyone, expand(rows, false), bad):
        yield ''.join('0' if i in excluded else '1' for i in range(len(rows)))


def check(case, path):
    count = case[1] if case[0] == '2pc' else 0
    args = [*case, path] if count else case
    data = run(RUST, *args, stdout=subprocess.PIPE).stdout
    fields = iter(map(int, data.split()))
    n = next(fields)
    fact = []
    for _ in range(n):
        fact.append(next(fields))
        for _ in range(next(fields)):
            next(fields)
    require(next(fields, None) is None, 'extra data')
    rust = run(RUST, 'measure', input=data, stdout=subprocess.PIPE).stdout
    labels, report = read_report(rust, n)
    raw = path.read_bytes() if count else b''
    require(len(raw) == count*n, 'wrong observation count')
    suffix = ' ' + ' '.join(map(str, [count, *raw]))
    output = run(BLOOD, input=data + suffix.encode(), stdout=subprocess.PIPE,
                 timeout=120).stdout.decode().splitlines()
    require(len(output) == (9 if count else 5), 'incomplete operator output')
    result = dict(model=case, states=n, goal=sum(fact), srtl_ns=report['ctl']['median_ns'])
    if count:
        rows = [raw[i:i+count] for i in range(0, len(raw), count)]
        require([all(v in (2, 3) for v in r) for r in rows] == fact, 'decision mismatch')
        require(output[:4] == list(reference(rows, fact)), 'knowledge mismatch')
        result['knowledge'] = [line.count('1') for line in output[:4]]
        output = output[4:]
    require(output[0] == labels, 'CTL labels disagree with Rust')
    times = [list(map(int, line.split())) for line in output[1:]]
    require(all(len(t) == 2 and min(t) > 0 for t in times), 'bad timing')
    result['samples_ns'] = times
    result['explicit_ns'], result['symbolic_ns'] = map(statistics.median, zip(*times[1:]))
    return result


if __name__ == '__main__':
    build()
    results = []
    with tempfile.TemporaryDirectory() as tmp:
        for i, case in enumerate(GRAPH):
            result = check(case, Path(tmp) / str(i))
            print(json.dumps(result), flush=True)
            results.append(result)
    (BASE / 'target/reuse.json').write_text(json.dumps(results, indent=2))
