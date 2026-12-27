#!/bin/bash
cd /tmp/claude-0/s/819529963963/scratchpad/cv/rank
w=$1; data=$2; n=$3
OMP_NUM_THREADS=1 ./cv3 run data=$data pos=0 seed=$((100000*w+1)) n=$n >> logs/gen_d${data}_w$w.log 2>&1
