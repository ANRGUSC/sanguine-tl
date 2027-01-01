import json,random,subprocess,hashlib
from pathlib import Path
rng=random.Random(71019)
keys=['flat','flatres','pair','pairres','wide','wideres']
models=json.load(open('predict/models.json'))
with open('predict/timing.jsonl','w') as out:
 for b in range(4):
  rng.shuffle(models)
  for m in models:
   k=m['key'];p=Path('data')/k;l=(p.with_suffix('.labels')).read_bytes()
   assert hashlib.sha256(p.read_bytes()).hexdigest()==m['sha'] and hashlib.sha256(l).hexdigest()==m['oracle']
   seq=keys[:];random.Random(f'71019-{k}-{b//2}').shuffle(seq)
   if b%2:seq.reverse()
   for v in seq:
    with p.open('rb') as f:r=subprocess.check_output(['./bench',v],stdin=f).splitlines()
    assert len(r)==5 and r[0]==b'labels '+l
    a=[list(map(int,x.split())) for x in r[1:]]
    assert all(j==row[0] and row[3]>=row[2]>0 and row[1]>0 for j,row in enumerate(a))
    print(json.dumps([k,b,v,a]),file=out,flush=True)
