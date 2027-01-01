from pathlib import Path
import os,subprocess,json,statistics,sys
med=statistics.median
f=Path(__file__).with_name('cache.jsonl')
if '--run' in sys.argv:
 with f.open('w') as out:
  for i in (1,2,0):
   p=Path('data')/str(i)
   for b in range(6):
    for k in (['blood','updated'] if b%2==0 else ['updated','blood']):
     for off in ([False,True] if (b//2+b)%2==0 else [True,False]):
      env=os.environ.copy();env.pop('BLOOD_RT_NOCACHE',None)
      if off:env['BLOOD_RT_NOCACHE']='1'
      with p.open('rb') as src:lines=subprocess.check_output(['stateright-tl/variants/'+k,'direct'],env=env,stdin=src).splitlines()
      assert lines[0]==b'labels '+p.with_suffix('.labels').read_bytes() and len(lines)==5
      a=[list(map(int,r.split())) for r in lines[1:]]
      assert all(r[0]==j and len(r)==4 and min(r[1:])>0 for j,r in enumerate(a))
      print(json.dumps([i,b,k,off,a]),file=out,flush=True)
rows=list(map(json.loads,f.read_text().splitlines()))
assert len(rows)==72
for i in range(3):
 for k in ['blood','updated']:
  t=[[med(sum(r[1:]) for r in a[1:])/1e6 for j,b,l,o,a in rows if (i,k,v)==(j,l,o)] for v in [False,True]]
  d=[b-a for a,b in zip(*t)]
  print(i,k,'default,disabled ms',*map(med,t),'ratio',med(t[1])/med(t[0]),'slower',sum(x>0 for x in d))
