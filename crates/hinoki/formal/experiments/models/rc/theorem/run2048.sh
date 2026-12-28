#!/bin/bash
# exact q = 0 kernel test on the executing prover of the REPOSITORY sources (PAD_WORDS = 2048, stock mixer)
S=/tmp/claude-0/s/819529963963/scratchpad/rc/theorem
BIN=$S/tgt2048/release/hinoki-rank-experiment
L=$S/logs
export RAYON_NUM_THREADS=1
KS="packed_log=13 rates=4,7 slacks=12,11 query_work=13 second_fold_log=3 data_words=3692"
JS="packed_log=15 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3 data_words=30916"
PAY="packed_log=16 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3 data_words=62280"
KSV="packed_log=17 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3 data_words=114581"
run(){ tag=$1; seed=$2; n=$3; shift 3; $BIN mode=x6-run "$@" seed=$seed trials=$n q=zero force= force_trials=1 > $L/p2048_$tag.log 2>&1; echo "EXIT $?" >> $L/p2048_$tag.log; }
( run ks13 28121301 12 $KS; run js2 28121302 4 $JS ) &
( run ksv17 28121303 3 $KSV; run pay 28121304 3 $PAY ) &
wait
