#!/bin/bash
. /tmp/claude-0/s/819529963963/scratchpad/cv/geoms/geo.sh
L=/tmp/claude-0/s/819529963963/scratchpad/rs/audit/logs
export RAYON_NUM_THREADS=1
P100="packed_log=17 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3 data_words=100656"
run(){ tag=$1; seed=$2; n=$3; shift 3; $BIN mode=x6-run "$@" seed=$seed trials=$n q=zero force= force_trials=1 > $L/pa_$tag.log 2>&1; echo "EXIT $?" >> $L/pa_$tag.log; }
( run js2 27122601 2 $JS; run pay16 27122602 1 $PAY ) &
( run ksv17 27122603 2 $KSV ) &
wait
