#!/bin/bash
R=/tmp/claude-0/s/819529963963/scratchpad/r3k/run
KS="packed_log=13 rates=4,7 slacks=12,11 query_work=13 second_fold_log=3 data_words=3692"
JS="packed_log=15 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3 data_words=30916"
PAY="packed_log=16 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3 data_words=62280"
KSV="packed_log=17 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3 data_words=114581"
: > $R/logs/timing.log
for rep in 1 2 3; do for cfg in "$KS" "$JS" "$PAY" "$KSV"; do for p in 2048 3072; do
  $R/tgt-h$p/release/hinoki-rank-experiment mode=x5-time $cfg seed=$((8000+rep)) trials=8 dump=0 2>&1 | grep TIME >> $R/logs/timing.log
done; done; done
echo done > $R/logs/timing.done
