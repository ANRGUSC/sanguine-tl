"""Rebuild paper tables with Python 3.10+ from archived workflow output."""
import json
from pathlib import Path
from statistics import median

ROOT = Path(__file__).resolve().parent / 'evidence'
def data(name):
    return json.loads((ROOT / (name+'.json')).read_text())

def require(ok):
    if not ok:
        raise ValueError("inconsistent evidence")

def row(*xs):
    print('|', ' | '.join(map(str,xs)), '|')

def header(*xs):
    row(*xs)
    row(*(['---']*len(xs)))

def storage():
    models = data('storage')
    if isinstance(models, dict):
        models = models['results']
    original = data('scale')
    require(len(models)==len(original)==3)
    header('Graph (ms)', 'SRTL fast', 'Forward', 'Reverse', 'Both', 'Blood', 'Fast / Blood', 'Both / Blood', 'Gap closed')
    phases = []
    for m, ref in zip(models, original, strict=True):
        for key in ('name','input_sha256','ag_sha256'):
            require(m[key]==ref[key])
        require(m['native']==ref['native_path'])
        vals = []
        for tag in ('base','forward','reverse','both','blood'):
            blocks = m['blocks'][tag]
            samples = [x for b in blocks for x in b['trials_ns']]
            require(len(blocks)==2 and len(samples)==6)
            require(all(sum(x[:3])==x[3] for x in samples))
            med = [median(col) for col in zip(*samples)]
            require(med==[m['medians'][tag][k] for k in ('build','ctl_ag','ltl_g','build_and_both')])
            vals.append(med[-1]/1e6)
            phases.append([m['name'],tag,*[f'{x/1e6:.4f}' for x in med[:3]],
                           f'{min(x[3] for x in samples)/1e6:.4f}–{max(x[3] for x in samples)/1e6:.4f}',
                           f"{max(b['peak_kib'] for b in blocks)/1024:.1f}"])
        a,_,_,b,c = vals
        row(m['name'],*[f'{v:.4f}' for v in vals],f'{a/c:.2f}×',f'{b/c:.2f}×',f'{(a-b)/(a-c):.1%}')
    print()
    header('Graph','Variant','Build ms','AG ms','G ms','Total range ms','Peak MiB')
    for phase in phases:
        row(*phase)

def source():
    models = data('source')
    require(len(models)==6)
    require({(m['name'], m['fault']) for m in models} ==
            {(name, fault) for name in ('raft','malachite','channel') for fault in (True,False)})
    header('Model','Fault','States','Pairs','First bad depth','Translate ms','BFS ms','Manyan ms','Z3 ms','Auto ms','Picked')
    for m in models:
        times = []
        for tag in ('bfs','manyan','z3','auto'):
            trials = m['raw'][tag]
            require(len(trials)==4 and all(t['verdict']==m['expected'] for t in trials))
            ns = median(t['ns'] for t in trials if not t['warmup'])
            require(ns==m['summary'][tag]['median_ns'])
            times.append(f'{ns/1e6:.3f}')
        row(m['name'],m['fault'],m['states'],m['pairs'],m['earliest'] or '—',
            f"{m['translate_ns']/1e6:.3f}",*times,', '.join(sorted(set(m['summary']['auto']['backend']))))

if __name__=='__main__':
    storage()
    print()
    source()
