import json,statistics as st
import sys
for m in json.load(open(sys.argv[1] if len(sys.argv)>1 else 'construction.json'))['results']:
 print(m['name'],'median ms: build AG G total | process totals | first totals')
 control='zero-direct' in m['blocks']
 for method in (['direct'] if control else ['generic','dense','direct']):
  times={}
  for engine in (['zero','blood','dev'] if control else ['base','both','blood','dev']):
   key=engine+'-'+method
   bs=m['blocks'][key]
   assert len(bs)==2 and all(len(b['trials_ns'])==3 for b in bs)
   rows=[t for b in bs for t in b['trials_ns']]
   assert all(sum(t[:3])==t[3] for t in rows)
   vals=[st.median(v)/1e6 for v in zip(*rows)]+[st.median(t[3] for t in b['trials_ns'])/1e6 for b in bs]+[b['warmup_ns'][3]/1e6 for b in bs]
   times[engine]=vals[3]
   print(key,*[round(x,4) for x in vals])
  print('dev/release',round(times['dev']/times['blood'],3))
