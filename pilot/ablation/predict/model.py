import numpy as np,json
from pathlib import Path
from statistics import median
from collections import defaultdict
P=Path(__file__).parent
m={x['key']:x for x in json.loads((P/'models.json').read_text())}
t=defaultdict(list)
for k,b,v,rows in map(json.loads,(P/'timing.jsonl').read_text().splitlines()):
 for q,j in [(1,2),(4,3)]:t[k,q,v].append(median(r[1]+r[j] for r in rows[1:])/1e6)
V=sorted(set(v for k,q,v in t))
X=[];T=[];F=[];K=[]
for k,r in m.items():
 n=r['n'];d=r['m']/n
 for q in (1,4):
  if not all(len(t[k,q,v])==4 for v in V):continue
  X.append([np.log2(n),np.log2(1+d),r['dead']/n,np.log2(q)])
  T.append([median(t[k,q,v]) for v in V]);F.append(r['family']);K.append((k,q))
T=np.array(T);X=np.array(X);F=np.array(F)
print('variants',*V)
for k,a in zip(K,T):print(*k,V[a.argmin()],*[round(y,5) for y in a])
if len(K)!=30:quit()
Y=np.log(T/T.min(axis=1)[:,None])
preds=np.zeros((len(T),3),dtype=int)
for f in sorted(set(F)):
 tr=F!=f;te=~tr
 A=(X-X[tr].mean(0))/np.maximum(1e-6,X[tr].std(0))
 w=np.linalg.solve(A[tr].T@A[tr]+4*np.eye(A.shape[1]),A[tr].T@(Y[tr]-Y[tr].mean(0)))
 preds[te,0]=np.argmin(A[te]@w+Y[tr].mean(0),axis=1)
 preds[te,1]=np.argmin(Y[tr].mean(0))
 preds[te,2]=V.index('flatres')
def metrics(p,idx):
 r=np.exp(Y[np.arange(len(T)),p])[idx]
 return np.round([np.exp(np.log(r).mean()),np.max(r),sum(r==1),sum(r<=1.1)],4)
for f in sorted(set(F))+['all']:
 idx=F==f if f!='all' else np.ones(len(T),bool)
 print(f,'ridge,train-best,split-res',*[metrics(p,idx) for p in preds.T])
print('predictions')
for k,p in zip(K,preds):print(*k,*[V[j] for j in p])
