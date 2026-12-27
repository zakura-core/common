#!/bin/bash
cd /tmp/claude-0/s/819529963963/scratchpad/rs/special
for g in ks13 js2 pay1 orc sap k69 p100 ksv full13 full16 full17; do
  ./km2 inv $g 0 31 3000 -1 > logs/invc_${g}_f0.log 2>&1
  for f in 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16; do
    n=200; if [ $f = 7 ] || [ $f = 10 ]; then n=2; fi
    ./km2 inv $g $f 31 $n -1 > logs/invc_${g}_f$f.log 2>&1
  done
done
echo done > logs/invq.done
