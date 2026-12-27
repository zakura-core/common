#!/bin/bash
# main runs: 12 honest transcripts + forced position sets + forced challenges (trial 0) + two-witness (trial 0)
. /tmp/claude-0/s/819529963963/scratchpad/cv/geoms/geo.sh
export RAYON_NUM_THREADS=4
FORCE="low,low0,alias0,alias1,octet,block,coset,fibre,lo15of16,rnd7of8+l1,ch:x1,ch:x0,ch:xb,ch:zdom,ch:zeq,ch:g0,ch:gall0,ch:g1,ch:qdom,ch:pdom,ch:x1+zdom+g0,ch:x0+zeq+gall0"
run() { tag=$1; seed=$2; shift 2; echo "\$ mode=x6-run $* seed=$seed trials=10 force=$FORCE force_trials=1 twow=1 twow_variants=honest,low,ch:x1 full_rank_trials=2" > $L/main_$tag.log
  $BIN mode=x6-run "$@" seed=$seed trials=10 force=$FORCE force_trials=1 twow=1 twow_variants=honest,low,ch:x1 full_rank_trials=2 >> $L/main_$tag.log 2>&1; echo "EXIT $?" >> $L/main_$tag.log; }
run ks13 7001 $KS
run js2 7101 $JS
run ksv17 7401 $KSV
run pay16 7201 $PAY
run k69 7301 $K69
echo done > $L/queueA.done
