import json,os,subprocess,tempfile
from pathlib import Path
from statistics import median
with open('predict/sim.jsonl','w') as out,tempfile.TemporaryDirectory() as temp:
 for i in [1,2]:
  for name in ['flat','reserve','blood','updated','both']:
   rust=name in ('flat','reserve')
   cmd=['./r19',name] if rust else ['stateright-tl/variants/'+name,'direct']
   path=temp+'/cg'
   args=['valgrind','--tool=callgrind','--collect-atstart=no','--cache-sim=yes','--branch-sim=yes','--D1=32768,8,64','--I1=32768,8,64','--LL=8388608,16,64','--callgrind-out-file='+path]
   if Path('vg').exists():args+=['--extra-debuginfo-path='+str(Path('vg').resolve())]
   with open('data/'+str(i),'rb') as src:
    rows=subprocess.check_output(args+cmd,stdin=src,env=dict(os.environ,LD_PRELOAD=str(Path('sim%d.so'%(5 if rust else 3)).resolve()))).splitlines()
   assert len(rows)==5 and rows[0]==b'labels '+Path('data/%d.labels'%i).read_bytes()
   for j in range(8):
    lines=Path(path+'.'+str(j+1)).read_text().splitlines()
    a=next(l for l in lines if l.startswith('events:')).split()[1:]
    b=next(l for l in lines if l.startswith('summary:')).split()[1:]
    d=dict(zip(a,map(int,b)));assert d['Ir']>10000
    print(json.dumps([i,name,j//2,j%2,d]),file=out,flush=True)
