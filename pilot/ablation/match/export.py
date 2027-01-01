import sys,json,hashlib
from pathlib import Path
sys.path.insert(0,'stateright-tl/sanguine/pilot')
from scale import safe_labels,table_file
sys.path.insert(0,'stateright-tl/integration/symbolic/consensus/malachite')
import exports
d=Path('data')
for i,r in enumerate(json.load(open('match/scale.json'))):
 name=r['name']
 if i: exports.export(d,exports.build(i==2),0,3,11,i==2)
 g=json.load(open((d if i else Path('.'))/(name+'.json')))
 p=table_file(g,d); labels=safe_labels(g)
 assert hashlib.sha256(p.read_bytes()).hexdigest()==r['input_sha256'] and hashlib.sha256(labels).hexdigest()==r['ag_sha256']
 p.rename(d/str(i));(d/(str(i)+'.labels')).write_bytes(labels)
 print(name,sum(not row for row in g['edges']),flush=True)
