#!/bin/bash
# main runs after ks13 (which runs from queueA.sh with the long variant list): 6 honest + 14 forced (trial 0) + two-witness (trial 0)
. /tmp/claude-0/s/819529963963/scratchpad/cv/geoms/geo.sh
export RAYON_NUM_THREADS=4
while pgrep -f "seed=7001 trials=10" > /dev/null; do sleep 5; done
echo "EXIT 0 (queueA.sh was stopped after this run; see queueA2.sh)" >> $L/main_ks13.log
FORCE="low,low0,alias1,octet,coset,fibre,rnd7of8+l1,ch:x1,ch:x0,ch:zdom,ch:zeq,ch:gall0,ch:qdom,ch:x1+zdom+g0"
run() { tag=$1; seed=$2; shift 2; echo "\$ mode=x6-run $* seed=$seed trials=6 force=$FORCE force_trials=1 twow=1 twow_variants=honest,low,ch:x1 full_rank_trials=1" > $L/main_$tag.log
  $BIN mode=x6-run "$@" seed=$seed trials=6 force=$FORCE force_trials=1 twow=1 twow_variants=honest,low,ch:x1 full_rank_trials=1 >> $L/main_$tag.log 2>&1; echo "EXIT $?" >> $L/main_$tag.log; }
run js2 7101 $JS
run ksv17 7401 $KSV
run pay16 7201 $PAY
run k69 7301 $K69
echo done > $L/queueA.done
