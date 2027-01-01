import subprocess as sp,json,random,time,hashlib
from pathlib import Path
cases={'srtl':('stateright-tl/variants/both','direct'),'blood':('stateright-tl/variants/blood','direct'),'new':('./r23','flat')}
for v in 'flat pair wide pairloop wideloop flatloop reserve nested'.split():cases[v]=('./r19',v)
rng=random.Random(575)
with open('match/raw.jsonl','w') as f:
 for i in [1,2,0]:
  p=Path('data')/str(i);labels=p.with_suffix('.labels').read_bytes()
  for block in range(6):
   if block%2==0:
    order=list(cases);rng.shuffle(order)
   else: order.reverse()
   for name in order:
    t=time.monotonic()
    with p.open('rb') as inp: lines=sp.check_output(cases[name],stdin=inp).splitlines()
    assert len(lines)==5 and lines[0]==b'labels '+labels
    a=[list(map(int,r.split())) for r in lines[1:]]
    assert all(j==r[0] and len(r)==4 and min(r[1:])>0 for j,r in enumerate(a))
    print(json.dumps([i,block,name,a]),file=f,flush=True)
    if i==0:print(block,name,round(time.monotonic()-t,2),flush=True)
