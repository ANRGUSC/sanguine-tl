"""Trusted fixtures only. The user-facing source reader does not compile input."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

from blood_source import extract_blood
from extract import extract
from projections import benchmark, rust_edges, summarize, transitions, PIN, ENGINES

ROOT = Path(__file__).resolve().parents[1]


def blood_edges(edges, fault):
    binary = os.environ['CHANNEL_FAULT' if fault else 'CHANNEL']
    inputs = ' '.join(str(n) for s, i in edges for n in (*s, i))
    rows = subprocess.check_output([binary], input=inputs, text=True, timeout=120).splitlines()
    native = {pair: tuple(map(int, row.split())) for pair, row in zip(edges, rows, strict=True)}
    if native != edges:
        raise ValueError('Blood transition mismatch')
    return native


def main():
    sr = Path(os.environ['SRTL_ROOT']).resolve()
    if subprocess.check_output(['git','rev-parse','HEAD'],cwd=sr,text=True).strip() != PIN:
        raise ValueError('wrong SRTL oracle')
    records = []
    for name, choices, depth, first in [('raft',16,12,6),('malachite',3,15,5),('channel',3,16,2)]:
        blood = name == 'channel'
        path = ROOT/'extraction/channel.blood' if blood else sr/'integration/symbolic/direct'/name/'step.rs'
        marker, replacement = ('data && fresh','data') if blood else ('let mutant = 0u64;', 'let mutant = 1u64;')
        for fault in (False, True):
            src = path.read_text()
            if src.count(marker) != 1:
                raise ValueError('mutation marker')
            if fault:
                src = src.replace(marker,replacement)
            t = time.perf_counter_ns()
            m = extract_blood(src,3,choices,depth) if blood else extract(src,choices,depth)
            translate_ns = time.perf_counter_ns() - t
            edges, dist = transitions(m)
            native = blood_edges(edges,fault) if blood else rust_edges(path, fault, edges)
            earliest = min((d for s,d in dist.items() if s[-1]), default=None)
            if earliest != (first if fault else None):
                raise ValueError('native outcome differs')
            expected = 'violation' if fault else 'safe_through'
            raw = benchmark(m,expected,native)
            summary = {k:summarize(v) for k,v in raw.items()}
            item = dict(name=name,fault=fault,sha256=hashlib.sha256(src.encode()).hexdigest(),
                        depth=depth,states=len(dist),pairs=len(edges),earliest=earliest,expected=expected,
                        translate_ns=translate_ns,summary=summary,raw=raw)
            print('SOURCE',json.dumps(item,separators=(',',':')),flush=True)
            records.append(item)
            (ROOT/'source-results.json').write_text(json.dumps(records,indent=2))
            if any(summary[k]['median_ns'] is None for k in ENGINES):
                raise ValueError('incomplete backend evidence')


if __name__ == '__main__':
    main()
