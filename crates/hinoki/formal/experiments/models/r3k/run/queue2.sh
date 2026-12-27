#!/bin/bash
R=/tmp/claude-0/s/819529963963/scratchpad/r3k/run
B=$R/tgt-h3072/release/hinoki-rank-experiment
KS="packed_log=13 rates=4,7 slacks=12,11 query_work=13 second_fold_log=3 data_words=3692"
JS="packed_log=15 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3 data_words=30916"
PAY="packed_log=16 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3 data_words=62280"
KSV="packed_log=17 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3 data_words=114581"
export RAYON_NUM_THREADS=2
$B mode=x5-run $KS seed=9301 trials=1 dump=0 replay=1 replay_cols=0 replay_random=8 > $R/logs/replay_ks13_p3072_full.log 2>&1
$B mode=x5-run $JS seed=9101 trials=1 dump=0 replay=1 replay_cols=512 replay_random=4 > $R/logs/replay_js2_p3072_512cols.log 2>&1
$B mode=x5-run $PAY seed=9401 trials=1 dump=0 replay=1 replay_cols=128 replay_random=2 > $R/logs/replay_pay16_p3072_128cols.log 2>&1
$B mode=x5-run $KSV seed=9201 trials=1 dump=0 replay=1 replay_cols=64 replay_random=2 > $R/logs/replay_ksv17_p3072_64cols.log 2>&1
echo QUEUE2 DONE > $R/logs/queue2.done
