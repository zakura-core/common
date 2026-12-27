#!/bin/bash
. /tmp/claude-0/s/819529963963/scratchpad/cv/geoms/geo.sh
L=/tmp/claude-0/s/819529963963/scratchpad/cv/final/logs
export RAYON_NUM_THREADS=1
P100="packed_log=17 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3 data_words=100656"
ORC="packed_log=15 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3 data_words=34525"
SAP="packed_log=15 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3 data_words=51931"
run(){ tag=$1; seed=$2; n=$3; shift 3; $BIN mode=x6-run "$@" seed=$seed trials=$n q=zero force= force_trials=1 > $L/fa_$tag.log 2>&1; echo "EXIT $?" >> $L/fa_$tag.log; }
( run js2 918273 4 $JS; run orc 918274 4 $ORC; run sap 918275 4 $SAP; run ks13 918279 4 $KS ) &
( run ksv17 918276 3 $KSV; run p100 918277 4 $P100 ) &
( run k69 918278 3 $K69 ) &
wait
