#!/bin/bash
# continuation of kernel.sh with fewer transcripts per data size (the machine is shared and slow):
# at least 10 transcripts per N in total. kern_ksv17.log holds trial 0 of seed 2712408; this continues with trials 1..3.
. /tmp/claude-0/s/819529963963/scratchpad/rp/impl/scripts/geo.sh
export RAYON_NUM_THREADS=1
run(){ tag=$1; seed=$2; first=$3; n=$4; shift 4; $BINP mode=x6-run "$@" seed=$seed first=$first trials=$n q=zero force= force_trials=1 full_rank_trials=$n > $R/logs/kern_$tag.log 2>&1; echo "EXIT $?" >> $R/logs/kern_$tag.log; }
( while kill -0 22678 2>/dev/null; do sleep 5; done; run js2 2712402 0 4 $JS; run orc 2712403 0 2 $ORC; run sap 2712404 0 2 $SAP; run pay16 2712405 0 2 $PAY ) &
( run ksv17b 2712408 1 3 $KSV; run k69 2712406 0 3 $K69; run p100 2712407 0 3 $P100 ) &
wait; echo done > $R/logs/kernel.done
