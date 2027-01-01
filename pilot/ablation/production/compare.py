"""Run from the parent of mainrust, stateright-tl, production, predict and data."""
from pathlib import Path
import subprocess,json,os,random,hashlib,sys,statistics
P=Path('production')
names=['standard','compact','import','blood']
models=json.load(open('predict/models.json'))
def run(trace,tuned):
 rng=random.Random(8627)
 path=P/('trace' if trace else 'times')
 with open(str(path)+str(tuned)+'.jsonl','w') as dst:
  for m in models:
   k=m['key']
   if (trace or tuned) and k not in ['1','2']:continue
   p=Path('data')/k
   l=p.with_suffix('.labels').read_bytes()
   assert hashlib.sha256(p.read_bytes()).hexdigest()==m['sha'] and hashlib.sha256(l).hexdigest()==m['oracle']
   order=names[:];rng.shuffle(order)
   for b in range(8):
    seq=order[b%4:]+order[:b%4]
    if b>=4:seq.reverse()
    for name in seq:
     if tuned and name in ('standard','compact'):continue
     blood=name=='blood'
     cmd=['stateright-tl/variants/updated','direct'] if blood else ['mainrust/target/release/examples/compact_bench',name]
     env=os.environ.copy()
     if tuned:env.update(MALLOC_TRIM_THRESHOLD_='33554432',MALLOC_MMAP_THRESHOLD_='4194304')
     if trace:env['LD_PRELOAD']=str(Path('trace3.so' if blood else 'trace4.so').resolve())
     with p.open('rb') as src:r=subprocess.run(cmd,stdin=src,capture_output=True,check=True,env=env)
     lines=r.stdout.splitlines()
     assert len(lines)==5 and lines[0]==b'labels '+l,(k,b,name,r.stderr[:100])
     a=[list(map(int,x.split())) for x in lines[1:]]
     assert all(x[0]==j and min(x[1:])>0 for j,x in enumerate(a))
     if trace:
      a=[list(map(int,x.split())) for x in r.stderr.splitlines()]
      assert len(a)==8 and all(len(x)==11 and x[:2]==[i//2,i%2] for i,x in enumerate(a))
     print(json.dumps([k,b,name,a]),file=dst,flush=True)
   print(k,trace,tuned,flush=True)
if __name__=='__main__':
 run(False,0)
 run(False,1)
 run(True,0)
 run(True,1)
