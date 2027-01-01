from pathlib import Path
import json,itertools,hashlib
P=Path(__file__).parent
def rows(f):return [json.loads(x) for x in (P/(f+'.jsonl')).read_text().splitlines()]
models=json.loads((P/'models.json').read_text());assert len(models)==15
for m in models:
 p=Path('data')/m['key']
 for path,key in [(p,'sha'),(p.with_suffix('.labels'),'oracle')]:
  assert hashlib.sha256(path.read_bytes()).hexdigest()==m[key]
r=rows('timing')
assert len(r)==360 and {tuple(x[:3]) for x in r}==set(itertools.product([x['key'] for x in models],range(4),'flat flatres pair pairres wide wideres'.split()))
for k,b,v,a in r:
 assert len(a)==4 and all(len(t)==4 and t[0]==i and t[3]>=t[2]>0 and t[1]>0 for i,t in enumerate(a))
for s in ['trim','heap']:
 for z in range(2):
  r=rows(s+str(z));assert len(r)==len({tuple(x[:4]) for x in r})==144
  for *_,a in r:assert len(a)==[4,8][z]
assert len(rows('alloc'))==66 and len(rows('sim'))==80
print('15 inputs and label hashes, 360 timing processes, 576 threshold runs, 66 allocation traces and 80 simulated phase records checked')
