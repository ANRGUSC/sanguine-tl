"""Offline advisory rule for the six Rust configurations, not an engine default."""
import json,math,argparse
from statistics import median
from pathlib import Path
from collections import defaultdict
from functools import lru_cache
import numpy as np
V=sorted('flat flatres pair pairres wide wideres'.split())
def features(n,m,dead,q):
 if n<1 or m<0 or not 0<=dead<=n or q<1:raise ValueError('invalid counts')
 return [math.log2(n),math.log2(1+m/n),dead/n,math.log2(q)]
@lru_cache(None)
def fit(exclude=None):
 p=Path(__file__).parent
 t=defaultdict(list)
 for line in (p/'timing.jsonl').read_text().splitlines():
  k,b,v,a=json.loads(line)
  for q,j in [(1,2),(4,3)]:t[k,q,v].append(median(x[1]+x[j] for x in a[1:]))
 X=[];Y=[]
 for r in json.loads((p/'models.json').read_text()):
  if r['family']==exclude:continue
  for q in (1,4):
   X.append(features(r['n'],r['m'],r['dead'],q))
   y=np.array([median(t[r['key'],q,v]) for v in V])
   Y.append(np.log(y/y.min()))
 X=np.array(X);Y=np.array(Y);mu=X.mean(0);scale=X.std(0).clip(1e-6)
 a=(X-mu)/scale;w=np.linalg.solve(a.T@a+4*np.eye(4),a.T@(Y-Y.mean(0)))
 return mu,scale,w,Y.mean(0)
def choose(n,m,dead,q,exclude=None):
 mu,scale,w,offset=fit(exclude)
 y=offset+((np.array(features(n,m,dead,q))-mu)/scale)@w
 return dict(recommended=V[offset.argmin()],experimental_ridge=V[y.argmin()])
if __name__=='__main__':
 a=argparse.ArgumentParser()
 for k in ('n','m','dead','q'):a.add_argument(k,type=int)
 print(choose(**vars(a.parse_args())))
