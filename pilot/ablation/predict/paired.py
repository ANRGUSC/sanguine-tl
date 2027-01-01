from pathlib import Path
from statistics import median
import json
P=Path(__file__).parent
for trial in ['trim','heap']:
 d={}
 for i,b,k,t,a in map(json.loads,(P/(trial+'0.jsonl')).read_text().splitlines()):
  d[i,b,k,t]=median(x[1]+x[2] for x in a[1:])/1e6
 for i in [1,2]:
  for t in ([0,1,2] if trial=='trim' else [0,131072,4194304]):
   gaps=[d[i,b,'reserve',t]-d[i,b,'updated',t] for b in range(6)]
   print(trial,i,t,round(median(gaps),4),round(min(gaps),4),round(max(gaps),4),sum(x>0 for x in gaps))
