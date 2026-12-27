#!/bin/bash
. /tmp/claude-0/s/819529963963/scratchpad/cv/geoms/geo.sh
L=/tmp/claude-0/s/819529963963/scratchpad/cv/review/logs
export RAYON_NUM_THREADS=1
run(){ tag=$1; seed=$2; n=$3; shift 3; $BIN mode=x6-run "$@" seed=$seed trials=$n q=zero force= force_trials=1 > $L/qz_$tag.log 2>&1; echo "EXIT $?" >> $L/qz_$tag.log; }
( run ks13 77101 40 $KS; run js2 77201 40 $JS ) &
( run pay16 77301 40 $PAY ) &
( run k69 77401 16 $K69 ) &
( run ksv17 77501 16 $KSV ) &
wait
