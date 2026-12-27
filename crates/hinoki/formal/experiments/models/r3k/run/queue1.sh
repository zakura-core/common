#!/bin/bash
R=/tmp/claude-0/s/819529963963/scratchpad/r3k/run
ALL=low,low0,alias0,alias1,octet,block,coset,fibre
SOME=low,alias1,coset
KS="packed_log=13 rates=4,7 slacks=12,11 query_work=13 second_fold_log=3 data_words=3692"
JS="packed_log=15 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3 data_words=30916"
PAY="packed_log=16 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3 data_words=62280"
KSV="packed_log=17 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3 data_words=114581"
$R/run.sh ks13_p3072 3072 3 $KS seed=7301 trials=30 force=$ALL force_trials=1 dump_trials=6
$R/run.sh js2_p3072 3072 3 $JS seed=7101 trials=30 force=$ALL force_trials=1 dump_trials=6
$R/run.sh ks13_p2048 2048 2 $KS seed=7301 trials=30 force=$SOME force_trials=1 dump_trials=3
$R/run.sh pay16_p3072 3072 2 $PAY seed=7401 trials=30 force=$SOME,fibre force_trials=1 dump_trials=3
$R/run.sh js2_p2048 2048 1 $JS seed=7101 trials=10 force=$SOME force_trials=1 dump_trials=2
$R/run.sh ksv17_p3072 3072 1 $KSV seed=7201 trials=4 force=low force_trials=1 dump_trials=1
$R/run.sh pay16_p2048 2048 1 $PAY seed=7401 trials=4 dump_trials=1
$R/run.sh ksv17_p2048 2048 1 $KSV seed=7201 trials=2 dump_trials=1
echo QUEUE1 DONE > $R/logs/queue1.done
