#!/bin/bash
# adversarial position sets, one transcript per mode and worker; exact rank on U whenever the count is not generic
cd /tmp/claude-0/s/819529963963/scratchpad/cv/rank
w=$1; shift
for m in "$@"; do OMP_NUM_THREADS=1 ./cv3 run pos=$m seed=$((7000+100*m+w)) n=1 >> logs/adv_w$w.log 2>&1; done
echo done >> logs/adv_w$w.log
