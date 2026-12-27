#!/bin/bash
R=/tmp/claude-0/s/819529963963/scratchpad/r3k/run
B=$R/tgt-h3072/release/hinoki-rank-experiment
JS="packed_log=15 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3 data_words=30916"
while [ ! -f $R/logs/queue2.done ]; do sleep 10; done
export RAYON_NUM_THREADS=2
$B mode=x5-run $JS seed=9102 trials=1 dump=0 replay=1 replay_cols=0 replay_random=4 > $R/logs/replay_js2_p3072_full.log 2>&1
echo done > $R/logs/queue2b.done
