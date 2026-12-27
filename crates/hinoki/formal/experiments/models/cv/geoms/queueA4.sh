#!/bin/bash
# after the ksv17 main run (stopped by hand once its two-witness lines are out): short exact runs for pay16 and k69
. /tmp/claude-0/s/819529963963/scratchpad/cv/geoms/geo.sh
export RAYON_NUM_THREADS=4
while kill -0 6750 2>/dev/null; do sleep 5; done
run() { tag=$1; seed=$2; n=$3; force=$4; extra=$5; shift 5; echo "\$ mode=x6-run $* seed=$seed trials=$n force=$force force_trials=1 $extra" > $L/main_$tag.log
  $BIN mode=x6-run "$@" seed=$seed trials=$n force=$force force_trials=1 $extra >> $L/main_$tag.log 2>&1; echo "EXIT $?" >> $L/main_$tag.log; }
run pay16 7201 2 low,ch:x0,ch:zeq "twow=1 twow_variants=honest full_rank_trials=1" $PAY
run k69 7301 1 low,ch:x0 "twow=1 twow_variants=honest full_rank_trials=1" $K69
echo done > $L/queueA.done
