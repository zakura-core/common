#!/bin/bash
cd /tmp/claude-0/s/819529963963/scratchpad/cv/rank
if [ "$1" = a ]; then
  for d in 34525 51931 62280; do OMP_NUM_THREADS=1 ./cv4 run data=$d pos=0 seed=4001 n=5 >> logs/gen_d${d}_w9.log 2>&1; done
  for d in 34525 51931 62280; do OMP_NUM_THREADS=1 ./cv4 run data=$d pos=2 seed=4101 n=1 >> logs/adv_d${d}.log 2>&1; OMP_NUM_THREADS=1 ./cv4 run data=$d pos=15 seed=4201 n=1 >> logs/adv_d${d}.log 2>&1; done
else
  OMP_NUM_THREADS=1 ./cv4 run pos=15 seed=9001 n=2 >> logs/adv_w9.log 2>&1
  OMP_NUM_THREADS=1 ./cv4 run pos=16 seed=9101 n=2 >> logs/adv_w9.log 2>&1
  OMP_NUM_THREADS=2 ./cv4 run pos=15 seed=9201 dead=6 full=1 >> logs/full_w9.log 2>&1
  OMP_NUM_THREADS=1 ./cv4 run pos=0 seed=9301 n=1 zeroq=1 >> logs/adv_w9.log 2>&1
fi
echo done
