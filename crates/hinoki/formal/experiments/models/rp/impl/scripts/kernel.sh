#!/bin/bash
# exact q = 0 kernel tests on the executing rule-P prover: 10 transcripts per circuit, fresh seeds
. /tmp/claude-0/s/819529963963/scratchpad/rp/impl/scripts/geo.sh
export RAYON_NUM_THREADS=1
run(){ tag=$1; seed=$2; n=$3; shift 3; $BINP mode=x6-run "$@" seed=$seed trials=$n q=zero force= force_trials=1 full_rank_trials=$n > $R/logs/kern_$tag.log 2>&1; echo "EXIT $?" >> $R/logs/kern_$tag.log; }
( run ks13 2712401 12 $KS; run js2 2712402 10 $JS; run pay16 2712405 10 $PAY; run orc 2712403 10 $ORC; run sap 2712404 10 $SAP ) &
( run ksv17 2712408 10 $KSV; run k69 2712406 10 $K69; run p100 2712407 10 $P100 ) &
wait; echo done > $R/logs/kernel.done
