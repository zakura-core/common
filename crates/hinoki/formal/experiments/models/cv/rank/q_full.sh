#!/bin/bash
cd /tmp/claude-0/s/819529963963/scratchpad/cv/rank
w=$1; shift
for a in "$@"; do OMP_NUM_THREADS=2 ./cv3 run full=1 $(echo $a | tr ',' ' ') >> logs/full_w$w.log 2>&1; done
echo done >> logs/full_w$w.log
