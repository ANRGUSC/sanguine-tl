from pathlib import Path
import os,random,subprocess,json
from statistics import median
C={'flat':['./r19','flat'],'reserve':['./r19','reserve'],'blood':['stateright-tl/variants/blood','direct'],'updated':['stateright-tl/variants/updated','direct']}
rng=random.Random(7941)
for trace in [False,True]:
 with open('predict/trim'+str(int(trace))+'.jsonl','w') as out:
  for i in [1,2]:
   for b in range(6):
    if b%2==0:
     order=[(k,t) for k in C for t in [0,1,2]];rng.shuffle(order)
    else:order.reverse()
    for k,t in order:
     env=os.environ.copy();env.pop('MALLOC_MMAP_THRESHOLD_',None)
     if t:env['MALLOC_TRIM_THRESHOLD_']='33554432'
     if t==2:env['MALLOC_MMAP_THRESHOLD_']='4194304'
     if trace:env['LD_PRELOAD']=str(Path('trace%d.so'%(5 if k in ('flat','reserve') else 3)).resolve())
     with open('data/'+str(i),'rb') as src:r=subprocess.run(C[k],stdin=src,env=env,capture_output=True,check=True)
     l=r.stdout.splitlines()
     assert len(l)==5 and l[0]==b'labels '+Path('data/%d.labels'%i).read_bytes()
     a=[list(map(int,x.split())) for x in (r.stderr.splitlines() if trace else l[1:])]
     assert len(a)==(8 if trace else 4)
     print(json.dumps([i,b,k,t,a]),file=out,flush=True)
