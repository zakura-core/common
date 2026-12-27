#!/bin/bash
cd /tmp/claude-0/s/819529963963/scratchpad/t100/audit
export OMP_NUM_THREADS=3 OMP_WAIT_POLICY=passive
run(){ bin=$1; shift; ./$bin "$@" -g0z -U -sigma; ./$bin "$@" -msg; }
for spec in "2048 30100" "2560 30100" "3072 29696" "4096 28672"; do set -- $spec
  { run rkb$1 -seed 9${1}1 -A $2 -p0 0-5 -x1 0,1 -nx1 3 -nx0 2
    run rkb$1 -seed 9${1}2 -A $2 -p0 8-13 -x1 1,0 -nx1 3 -nx0 2
    run rkb$1 -seed 9${1}3 -A $2 -nx0 3 -x1 0,1 -nx1 4; } > audit$1.log 2>&1
done
echo DONE > done.flag
