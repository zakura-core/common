#!/bin/bash
R=/tmp/claude-0/s/819529963963/scratchpad/r3k/run
JS="packed_log=15 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3 data_words=30916"
PAY="packed_log=16 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3 data_words=62280"
KSV="packed_log=17 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3 data_words=114581"
while [ ! -f $R/logs/queue1.done ]; do sleep 10; done
$R/run.sh js2_p2048_b 2048 0 $JS seed=7101 first=10 trials=20 dump_trials=0
$R/run.sh ksv17_p3072_b 3072 0 $KSV seed=7201 first=4 trials=26 dump_trials=0
$R/run.sh pay16_p2048_b 2048 0 $PAY seed=7401 first=4 trials=26 dump_trials=0
$R/run.sh ksv17_p2048_b 2048 0 $KSV seed=7201 first=2 trials=10 dump_trials=0
X=lo15of16,rnd15of16,rnd7of8+l1,lo15of16+l1,rnd31of32
$R/run.sh js2_p3072_extra 3072 0 $JS seed=7151 trials=1 force=$X force_trials=1 dump_trials=0 dump=0
echo done > $R/logs/queue4.done
