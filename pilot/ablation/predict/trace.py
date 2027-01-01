import subprocess as s,json,os
from pathlib import Path
for i in [3,5]:
 s.run(['gcc','-O2','-shared','-fPIC','-DEND='+str(i),'predict/trace.c','-o',f'trace{i}.so'],check=True)
with open('predict/alloc.jsonl','w') as f:
 for k in ['1','2','ring10','fork10','vote8','broadcast13','0']:
  for v in ['flat','reserve','both','blood','updated','updated_off']:
   rust=v in ('flat','reserve')
   cmd=['./r19',v] if rust else ['stateright-tl/variants/'+v.split('_')[0],'direct']
   env=dict(os.environ,LD_PRELOAD=str(Path('trace%d.so'%(5 if rust else 3)).resolve()))
   if v.endswith('_off'):env['BLOOD_RT_NOCACHE']='1'
   for b in range(3 if k in ('1','2') else 1):
    with open('data/'+k,'rb') as fp:r=s.run(cmd,env=env,stdin=fp,capture_output=True,check=True)
    assert r.stdout.splitlines()[0]==b'labels '+Path('data/'+k+'.labels').read_bytes()
    a=[list(map(int,line.split())) for line in r.stderr.splitlines()]
    assert len(a)==8 and all(x[:2]==[j//2,j%2] and len(x)==11 for j,x in enumerate(a))
    print(json.dumps([k,v,b,a]),file=f,flush=True)
