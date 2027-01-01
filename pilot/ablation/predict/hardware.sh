set -eu
for e in 3 5; do gcc -O2 -shared -fPIC -DEND=$e predict/hardware.c -o hw$e.so;done
for i in 1 2; do
 for name in reserve flat both updated blood; do
 case $name in reserve|flat) binary=./r19; mode=$name; end=5;; *) binary=stateright-tl/variants/$name;mode=direct;end=3;;esac
 for ev in 0 1 3 5; do
  EV=$ev LD_PRELOAD=$PWD/hw$end.so "$binary" "$mode" <data/$i >hw.tmp 2>hw.err || { cat hw.err >&2;exit 77; }
  python3 -c 'import sys,pathlib; l=open("hw.tmp","rb").read().splitlines(); assert len(l)==5 and l[0]==b"labels "+pathlib.Path(sys.argv[1]).read_bytes() and len(open("hw.err").readlines())==8' data/$i.labels
  awk -v i=$i -v k=$name -v e=$ev '{print i,k,e,$0}' hw.err
 done
 done
done
