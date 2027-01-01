import json,hashlib
from pathlib import Path
for i,r in enumerate(json.load(open('match/scale.json'))):
 for suffix,key in [('', 'input_sha256'),('.labels','ag_sha256')]:
  assert hashlib.sha256(Path('data/'+str(i)+suffix).read_bytes()).hexdigest()==r[key]
for f,n in [('raw',11),('alloc',8),('cap',8)]:
 rows=[json.loads(x) for x in Path('match/'+f+'.jsonl').read_text().splitlines()]
 assert len(rows)==18*n==len({(i,b,k) for i,b,k,a in rows})
 for j in range(0,len(rows),2*n):
  assert [r[2] for r in rows[j:j+n]]==[r[2] for r in rows[j+n:j+2*n]][::-1]
 print(f,len(rows),'processes')
