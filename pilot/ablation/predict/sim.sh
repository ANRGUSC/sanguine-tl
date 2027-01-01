set -e
for i in 3 5;do gcc -O2 -Ivg/usr/include -DEND=$i -shared -fPIC predict/sim.c -o sim$i.so;done
python predict/sim.py
