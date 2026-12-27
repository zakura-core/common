#!/bin/bash
. /tmp/claude-0/s/819529963963/scratchpad/cv/geoms/geo.sh
L=/tmp/claude-0/s/819529963963/scratchpad/cv/review/logs
export RAYON_NUM_THREADS=1
run(){ tag=$1; seed=$2; n=$3; shift 3; $BIN mode=x6-run "$@" seed=$seed trials=$n q=zero force= force_trials=1 > $L/qz2_$tag.log 2>&1; echo "EXIT $?" >> $L/qz2_$tag.log; }
( run k69 78401 24 $K69; run ks13 78101 60 $KS ) &
( sleep 240; run ksv17 78501 24 $KSV; run pay16 78301 40 $PAY ) &
wait
