import json,numpy as np
from pathlib import Path
from statistics import median
D={}
P=Path(__file__).parent
for k,b,v,r in map(json.loads,(P/'timing.jsonl').read_text().splitlines()):
 for q,j in [(1,2),(4,3)]:D[k,b,v,q]=median(x[1]+x[j] for x in r[1:])
V=sorted({r[2] for r in D})
for cutoff in (1,2):
 scores=[]
 for m in json.loads((P/'models.json').read_text()):
  for q in (1,4):
   t=np.array([[D[m['key'],b,v,q] for v in V] for b in range(4)])
   a=np.median(t[:cutoff],axis=0);b=np.median(t[cutoff:],axis=0)
   scores.append(b[[np.argmin(a),V.index('pairres')]]/min(b))
 x=np.array(scores)
 print(cutoff,'pilot vs fixed',np.exp(np.log(x).mean(0)),x.max(0),(x<=1.1).sum(0))
