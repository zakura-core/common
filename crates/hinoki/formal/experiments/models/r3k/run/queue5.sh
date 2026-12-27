#!/bin/bash
R=/tmp/claude-0/s/819529963963/scratchpad/r3k/run
B=$R/tgt-h3072/release/hinoki-rank-experiment
KS="packed_log=13 rates=4,7 slacks=12,11 query_work=13 second_fold_log=3 data_words=3692"
JS="packed_log=15 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3 data_words=30916"
KSV="packed_log=17 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3 data_words=114581"
export RAYON_NUM_THREADS=2 OMP_NUM_THREADS=1 OMP_WAIT_POLICY=passive
mkdir -p $R/dump/replay
$B mode=x5-run out=$R/dump/replay $KS seed=9302 trials=1 dump=1 replay=1 replay_cols=0 replay_random=8 > $R/logs/replay2_ks13_p3072_full.log 2>&1
for f in $R/dump/replay/*.bin; do $R/mx $f >> $R/logs/replay2_ks13_p3072_full.log 2>&1; rm -f $f; done
$B mode=x5-run out=$R/dump/replay $JS seed=9103 trials=1 dump=1 replay=1 replay_cols=0 replay_random=4 > $R/logs/replay2_js2_p3072_full.log 2>&1
for f in $R/dump/replay/*.bin; do $R/mx $f >> $R/logs/replay2_js2_p3072_full.log 2>&1; rm -f $f; done
$B mode=x5-run out=$R/dump/replay $KSV seed=9203 trials=1 dump=1 replay=1 replay_cols=256 replay_random=2 > $R/logs/replay2_ksv17_p3072_256cols.log 2>&1
for f in $R/dump/replay/*.bin; do $R/mx $f >> $R/logs/replay2_ksv17_p3072_256cols.log 2>&1; rm -f $f; done
echo done > $R/logs/queue5.done
