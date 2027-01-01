from pathlib import Path
import json,hashlib
D=Path('data')
def step(f,n,s):
 if f=='vote':
  # single transaction coordinator collects yes/no votes then commits or aborts
  if s<0:return
  for i in range(n):
   if not s>>(2*i)&3:
    for vote in (1,2):yield s|(vote<<(2*i))
  if s&sum(2<<(2*i) for i in range(n)):yield -1
  elif s.bit_count()==n:yield -2
 if f=='fork':
  # each philosopher picks up left, then right, then releases both
  for i in range(n):
   x=s>>(2*i)&3
   if x==0 and (s>>(2*((i-1)%n))&3)!=2:yield s+(1<<(2*i))
   if x==1 and (s>>(2*((i+1)%n))&3)==0:yield s+(1<<(2*i))
   if x==2:yield s-(2<<(2*i))
 if f=='broadcast':
  # node zero reliably floods a complete network, separate sender choices
  for i in range(n):
   if s>>i&1:
    for j in range(n):
     if not (s>>j&1):yield s|(1<<j)
 if f=='ring':
  # circulating token and independent pending requests
  p,b=divmod(s,1<<n)
  yield ((p+1)%n<<n)|(b&~(1<<p))
  for j in range(n):
   if not b>>j&1:yield s|(1<<j)
def make(f,n):
 states=[int(f=='broadcast')];ids={states[0]:0};rows=[]
 for s in states:
  row=[]
  for t in step(f,n,s):
   if t not in ids:ids[t]=len(states);states.append(t)
   row.append(ids[t])
  rows.append(row)
 # Stress predicates deliberately independent of protocol correctness
 bad=[int(i%257==256) for i in range(len(rows))]
 rev=[[] for _ in rows]
 for i,r in enumerate(rows):
  for j in r:rev[j].append(i)
 q=[i for i,v in enumerate(bad) if v];ok=bytearray(b'1'*len(rows))
 for j in q:ok[j]=48
 for j in q:
  for i in rev[j]:
   if ok[i]==49:ok[i]=48;q.append(i)
 key=f+str(n)
 with (D/key).open('w') as out:
  out.write(str(len(rows)))
  for b,r in zip(bad,rows):out.write(' '+' '.join(map(str,[1-b,len(r),*r])))
 (D/(key+'.labels')).write_bytes(ok)
 return key
def stats(k,f):
 p=D/k;raw=p.read_bytes();a=iter(map(int,raw.split()));n=next(a);m=z=b=h=0
 for i in range(n):
  b+=1-next(a);d=next(a);m+=d;z+=d==0;h=max(h,d)
  for j in range(d):next(a)
 assert next(a,None)==None
 labels=(D/(k+'.labels')).read_bytes()
 assert len(labels)==n
 return dict(key=k,family=f,n=n,m=m,dead=z,bad=b,maxdegree=h,sha=hashlib.sha256(raw).hexdigest(),oracle=hashlib.sha256(labels).hexdigest())
items=[stats(str(i),f) for i,f in enumerate(['raft','mal','mal'])]
for f,ns in dict(vote=[6,8,10],fork=[8,10,12],broadcast=[10,13,15],ring=[7,10,13]).items():
 for n in ns:
  x=stats(make(f,n),f);print(f,n,x['n'],x['m'],flush=True);items.append(x)
Path('predict/models.json').write_text(json.dumps(items,indent=2))
