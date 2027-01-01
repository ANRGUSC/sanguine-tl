from statistics import median as med
from pathlib import Path
import json
from collections import defaultdict
P=Path(__file__).parent
for tuned in (0,1):
 times=defaultdict(list)
 for line in (P/f'times{tuned}.jsonl').read_text().splitlines():
  k,b,name,a=json.loads(line)
  assert b==len(times[k,name]) and len(a)==4
  times[k,name].append([med(x[j] for x in a[1:])/1e6 for j in [1,2]]+[med(x[1]+x[2] for x in a[1:])/1e6,(a[0][1]+a[0][2])/1e6])
 faults=defaultdict(list)
 for line in (P/f'trace{tuned}.jsonl').read_text().splitlines():
  k,b,name,a=json.loads(line)
  assert b==len(faults[k,name])
  faults[k,name].append([med(x[-1]+y[-1] for x,y in zip(a[2::2],a[3::2])),med(x[8] for x in a[2::2]),med(x[9] for x in a[2::2])])
 assert len(times)==(4 if tuned else 60) and len(faults)==(4 if tuned else 8)
 assert all(len(z)==8 for z in list(times.values())+list(faults.values()))
 print('policy',tuned,'model variant build AG total first min max | faults buildNetBytes buildPeakDelta')
 for k,name in sorted(times):
  group=times[k,name];s=[z[2] for z in group]
  print(k,name,*[round(med(col),5) for col in zip(*group)],round(min(s),4),round(max(s),4),*[med(col) for col in zip(*faults.get((k,name),[]))])
 for k in sorted({k for k,_ in times}):
  names=['import','blood'] if tuned else ['standard','compact','import','blood']
  z={n:[a[2] for a in times[k,n]] for n in names}
  print('paired',k,'import minus blood',round(med([x-y for x,y in zip(z['import'],z['blood'])]),4),'import wins',sum(x<y for x,y in zip(z['import'],z['blood'])))
 if not tuned:
  import statistics
  keys=sorted({k for k,_ in times})
  for a,b in [('standard','compact'),('standard','import'),('import','blood')]:
   ratios=[med(x[2] for x in times[k,a])/med(x[2] for x in times[k,b]) for k in keys]
   print(a,b,'geomean',statistics.geometric_mean(ratios),'range',min(ratios),max(ratios),'above 1',sum(t>1 for t in ratios))
