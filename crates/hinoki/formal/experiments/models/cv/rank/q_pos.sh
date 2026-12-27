#!/bin/bash
cd /tmp/claude-0/s/819529963963/scratchpad/cv/rank
OMP_NUM_THREADS=1 ./cv3 poscert pos=0 seed=$((1000000*$1)) n=4000 >> logs/poscert_gen_w$1.log 2>&1
for m in $2; do OMP_NUM_THREADS=1 ./cv3 poscert pos=$m seed=$((500000+1000*m)) n=300 >> logs/poscert_adv_w$1.log 2>&1; done
echo done >> logs/poscert_adv_w$1.log
