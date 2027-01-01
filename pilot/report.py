"""Recompute tables in PAPER.md from recorded CI samples."""
import json
from pathlib import Path
from statistics import median

HERE = Path(__file__).resolve().parent / "evidence"


def show(value):
    return f'{value / 1_000_000:.4f}' if value is not None else 'unknown'


def results(scale, projections):
    print("### Matched graph workloads\n")
    print("Times are milliseconds. RSS is the maximum across two process blocks in MiB.\n")
    print("| Graph | States | Edges | Engine | Build | AG | G | Combined | RSS |")
    print("|---|---:|---:|---|---:|---:|---:|---:|---:|")
    for row in scale:
        for engine, data in row['measurements'].items():
            samples = [s for b in data['blocks'] for s in b['trials_ns']]
            assert len(samples) == 6 and all(sum(s[:3]) == s[3] for s in samples)
            med = list(map(median, zip(*samples)))
            assert med == [data['median_ns'][k] for k in ('build','ctl_ag','ltl_g','build_and_both')]
            rss = max(b['peak_kib'] for b in data['blocks']) / 1024
            print(f"| {row['name']} | {row['states']:,} | {row['edges']:,} | {engine} |",
                  ' | '.join(map(show, med)), f"| {rss:.1f} |")
    print("\n### Within-engine speedup\n")
    print("Stock median divided by planned median. Values below one are slower.\n")
    print("| Graph | Engine | G | Conjunction | Exclusion | Edge | Initial | F control |")
    print("|---|---|---:|---:|---:|---:|---:|---:|")
    for row in scale:
        for engine, data in row['measurements'].items():
            ratios = []
            for k in ['atom','and','never','edge','initial','fallback']:
                q = data['queries'][k]
                assert len(q['ns']) == 6
                a,b = map(median,zip(*q['ns']))
                assert [a,b] == q['median_ns']
                ratios.append(f'{a/b:.2f}×')
            print(f"| {row['name']} | {engine} |", ' | '.join(ratios), '|')
    print("\n### Reverse-index control in Rust\n")
    print("Milliseconds per index and propagation. Ratio compares median sums.\n")
    print("| Graph | Nested build | Nested AG | CSR build | CSR AG | Nested / CSR |")
    print("|---|---:|---:|---:|---:|---:|")
    for row in scale:
        pairs = [row['layout'][k][2:] for k in ('nested','csr')]
        m = [show(median(col)) for p in pairs for col in zip(*p)]
        a,b = [median(map(sum,p)) for p in pairs]
        print(f"| {row['name']} |", ' | '.join(m), f"| {a/b:.2f}× |")
    print("\n### Restricted schedule timings\n")
    print("Milliseconds per query. The last column lists selected engines in recorded auto trials.\n")
    print("| Schedule | Fault | Depth | Pairs | BFS | Manyan | Z3 | Auto | Choice |")
    print("|---|---|---:|---:|---:|---:|---:|---:|---|")
    for r in projections:
        cells = []
        for key in ('bfs','manyan','z3','auto'):
            raw = r['raw'][key]
            decided = all(x['verdict'] == r['expected'] for x in raw)
            ns = median(x['ns'] for x in raw[1:]) if len(raw)==4 and decided else None
            assert ns == r[key]['median_ns']
            cells.append(show(ns))
        auto = sorted(set(str(x['backend']) for x in r['raw']['auto']))
        print(f"| {r['name']} | {r['fault']} | {r['depth']} | {r['transitions']} |",
              ' | '.join(cells), '|', ', '.join(auto), '|')


if __name__ == '__main__':
    results(*(json.loads((HERE / f'{n}.json').read_text()) for n in ('scale','projections')))
    follow = json.loads((HERE / 'adaptive.json').read_text())
    print("\n### Adaptive policy and credit control\n")
    print("| Model | Fault | BFS ms | Manyan ms | Z3 ms | Auto ms | Auto choice |")
    print("|---|---|---:|---:|---:|---:|---|")
    for r in follow:
        cells = []
        for k in ('bfs','manyan','z3','auto'):
            raw = r['raw'][k]
            decided = all(x['verdict'] == r['expected'] for x in raw)
            ns = median(x['ns'] for x in raw[1:]) if len(raw)==4 and decided else None
            assert ns == r[k]['median_ns']
            cells.append(show(ns))
        choices = sorted(set(str(x['backend']) for x in r['raw']['auto']))
        print(f"| {r['name']} | {r['fault']} |", ' | '.join(cells), '|', ', '.join(choices), '|')
    repeat = json.loads((HERE / 'replicate.json').read_text())
    original = json.loads((HERE / 'scale.json').read_text())
    print("\n### Replication of the matched graph workload\n")
    print("| Model | SRTL ms | Sanguine ms | SRTL / Sanguine |")
    print("|---|---:|---:|---:|")
    for first, row in zip(original, repeat, strict=True):
        assert all(first[k] == row[k] for k in ('name','input_sha256','ag_sha256','native_path'))
        a,b = [median(t[3] for block in row['measurements'][engine]['blocks']
                      for t in block['trials_ns']) for engine in ('srtl','sanguine')]
        print(f"| {row['name']} | {show(a)} | {show(b)} | {a/b:.2f}× |")
