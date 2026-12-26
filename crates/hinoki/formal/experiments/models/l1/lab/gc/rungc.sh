#!/bin/bash
cd /tmp/claude-0/s/819529963963/scratchpad/l1/lab/gc
export OMP_NUM_THREADS=${T:-1}
( time ./gc gc2 ) > gc2_all.log 2>&1
for job in "4 16 0" "4 16 1" "6 3 0" "6 3 1" "5 4 0" "5 4 1" "7 2 0" "7 2 1" "5 5 0" "5 5 1" "7 3 0" "7 3 1"; do set -- $job
  ( time ./gc theta $1 $2 $3 ) > theta_c$1_k$2_inv$3.log 2>&1
done
