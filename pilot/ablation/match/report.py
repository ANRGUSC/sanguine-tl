import json,statistics as st
from pathlib import Path
from collections import defaultdict
med=st.median
data=defaultdict(dict)
for row in Path(__file__).with_name('raw.jsonl').read_text().splitlines():
 i,b,k,a=json.loads(row)
 data[i,k][b]=[med(v)/1e6 for v in zip(*[(x,y,x+y) for _,x,y,_ in a[1:]])]+[(a[0][1]+a[0][2])/1e6]
for i in range(3):
 print('model',i,'build AG total initial')
 for j,k in sorted(data):
  if i==j:print(k,*[round(med(v),4) for v in zip(*data[i,k].values())])
 print('paired differences: median, min, max, positive count')
 for x,y in [('srtl','blood'),('srtl','flat'),('flat','blood'),('new','flat'),('wide','pair'),('wideloop','pairloop'),('pairloop','pair'),('wideloop','wide'),('pair','flat'),('nested','flat'),('flat','reserve'),('srtl','wideloop')]:
  d=[data[i,x][b][2]-data[i,y][b][2] for b in data[i,x].keys()&data[i,y].keys()]
  if d:print(x,y,*[round(z,4) for z in [med(d),min(d),max(d)]],sum(v>0 for v in d))
