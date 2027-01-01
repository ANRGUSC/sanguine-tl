import subprocess,json,random,hashlib
from pathlib import Path
from statistics import median
names=['both','blood','updated']
def report():
 rows=[json.loads(x) for x in Path('match/final.jsonl').read_text().splitlines()]
 assert len(rows)==54
 for i in range(3):
  print(i,'build AG G total | initial total | range')
  times={}
  for name in names:
   group=[a for j,b,k,a in rows if i==j and k==name]
   assert len(group)==6
   times[name]=[median(sum(r[1:]) for r in a[1:])/1e6 for a in group]
   v=[median(median(r[s] for r in a[1:]) for a in group)/1e6 for s in [1,2,3]]
   t=times[name]
   print(name,*[round(x,5) for x in v+[median(t),median(sum(a[0][1:]) for a in group)/1e6,min(t),max(t)]])
  d=[a-b for a,b in zip(times['blood'],times['updated'])]
  print('paired savings',median(d),min(d),max(d),sum(x>0 for x in d),'percent',100*(1-median(times['updated'])/median(times['blood'])))
if __name__=='__main__':
 import sys
 if '--run' in sys.argv:
  with open('match/final.jsonl','w') as f:
   for i,ref in enumerate(json.load(open('match/scale.json'))):
    p=Path('data')/str(i);labels=p.with_suffix('.labels').read_bytes()
    assert hashlib.sha256(labels).hexdigest()==ref['ag_sha256'] and hashlib.sha256(p.read_bytes()).hexdigest()==ref['input_sha256']
    import itertools
    orders=list(itertools.permutations(names));random.Random(612+i).shuffle(orders)
    for b,order in enumerate(orders):
     for name in order:
      with p.open('rb') as inp: lines=subprocess.check_output(['stateright-tl/variants/'+name,'direct'],stdin=inp).splitlines()
      assert len(lines)==5 and lines[0]==b'labels '+labels
      a=[list(map(int,r.split())) for r in lines[1:]]
      assert all(j==r[0] and len(r)==4 and min(r[1:])>0 for j,r in enumerate(a))
      print(json.dumps([i,b,name,a]),file=f,flush=True)
 report()
