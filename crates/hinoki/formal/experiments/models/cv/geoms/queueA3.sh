#!/bin/bash
# main runs after ks13 (which runs from queueA.sh with the long variant list), in two passes over the geometries
. /tmp/claude-0/s/819529963963/scratchpad/cv/geoms/geo.sh
export RAYON_NUM_THREADS=4
while pgrep -f "seed=7001 trials=10" > /dev/null; do sleep 5; done
echo "EXIT 0 (queueA.sh was stopped after this run; see queueA3.sh)" >> $L/main_ks13.log
run() { tag=$1; seed=$2; n=$3; force=$4; extra=$5; shift 5; echo "\$ mode=x6-run $* seed=$seed trials=$n force=$force force_trials=1 $extra" > $L/main_$tag.log
  $BIN mode=x6-run "$@" seed=$seed trials=$n force=$force force_trials=1 $extra >> $L/main_$tag.log 2>&1; echo "EXIT $?" >> $L/main_$tag.log; }
F1="low,alias1,coset,fibre,ch:x1,ch:x0,ch:zeq,ch:gall0"
F2="low0,octet,rnd7of8+l1,ch:zdom,ch:qdom,ch:x1+zdom+g0"
X1="twow=1 twow_variants=honest,low full_rank_trials=1"
run js2 7101 3 $F1 "$X1" $JS
run ksv17 7401 3 $F1 "$X1" $KSV
run pay16 7201 3 $F1 "$X1" $PAY
run k69 7301 3 $F1 "$X1" $K69
run js2_b 7151 4 $F2 "full_rank_trials=0" $JS
run ksv17_b 7451 4 $F2 "full_rank_trials=0" $KSV
run pay16_b 7251 4 $F2 "full_rank_trials=0" $PAY
run k69_b 7351 4 $F2 "full_rank_trials=0" $K69
echo done > $L/queueA.done
