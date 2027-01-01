import json
from statistics import median as M
from pathlib import Path
from collections import defaultdict
D=defaultdict(list)
for trace in [0,1]:
 for i,b,k,t,a in map(json.loads,(Path(__file__).parent/f'heap{trace}.jsonl').read_text().splitlines()):
  if trace:D[i,k,t,1].append(M(x[-1]+y[-1] for x,y in zip(a[2::2],a[3::2])))
  else:D[i,k,t,0].append(M(x[1]+x[2] for x in a[1:])/1e6)
for i in [1,2]:
 for k in ['flat','reserve','blood','updated']:
  print(i,k,*[(round(M(D[i,k,t,0]),4),M(D[i,k,t,1])) for t in (0,131072,4194304)])
