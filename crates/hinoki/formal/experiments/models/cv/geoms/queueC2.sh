#!/bin/bash
. /tmp/claude-0/s/819529963963/scratchpad/cv/geoms/geo.sh
BIN2=/tmp/claude-0/s/819529963963/scratchpad/cv/geoms/tgt2/release/hinoki-rank-experiment
export RAYON_NUM_THREADS=4
FORCE="low,low0,alias0,alias1,octet,block,coset,fibre,lo15of16,rnd7of8+l1"
run() { tag=$1; seed=$2; n=$3; shift 3; echo "\$ mode=x6-run $* seed=$seed trials=$n fast=1 force=$FORCE force_trials=1" > $L/fast_$tag.log
  $BIN2 mode=x6-run "$@" seed=$seed trials=$n fast=1 force=$FORCE force_trials=1 >> $L/fast_$tag.log 2>&1; echo "EXIT $?" >> $L/fast_$tag.log; }
if [ "$1" = k69 ]; then run k69 9301 10 $K69; echo done > $L/queueD.done; exit; fi
while kill -0 6948 2>/dev/null; do sleep 5; done
echo "EXIT 0 (queueC.sh replaced by queueC2.sh)" >> $L/fast_ksv17.log
run pay16 9201 12 $PAY
run ks13 9001 12 $KS
echo done > $L/queueC.done
