import json,statistics,collections
from pathlib import Path
P=Path(__file__).parent
for name in ['alloc','sim']:
 d=collections.defaultdict(list)
 for a in map(json.loads,(P/(name+'.jsonl')).read_text().splitlines()):
  if name=='alloc':
   k,v,b,rows=a
   for j,s,*z in rows:
    if j:d[k,v,s].append(z)
  else:
   k,v,j,s,z=a
   if j:d[str(k),v,s].append([z['Ir'],z['Dr']+z['Dw'],z['D1mr']+z['D1mw'],z.get('DLmr',0)+z.get('DLmw',0),z.get('Bcm',0)+z.get('Bim',0)])
 print(name)
 for k,rows in d.items():print(*k,*[statistics.median(x) for x in zip(*rows)])
