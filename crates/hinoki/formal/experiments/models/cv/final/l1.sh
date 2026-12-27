#!/bin/bash
export RAYON_NUM_THREADS=1
for s in 551001 551002 551003 551004; do /tmp/claude-0/s/819529963963/scratchpad/r3k/run/tgt-h3072/release/hinoki-rank-experiment mode=r3-inst packed_log=16 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3 data_words=30916 seed=$s q=random fold0=1111 fold1=111 pos0=0 > /tmp/claude-0/s/819529963963/scratchpad/cv/final/logs/l1_bool_$s.log 2>&1; done
/tmp/claude-0/s/819529963963/scratchpad/r3k/run/tgt-h3072/release/hinoki-rank-experiment mode=r3-inst packed_log=16 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3 data_words=30916 seed=551009 q=random pos0=0 > /tmp/claude-0/s/819529963963/scratchpad/cv/final/logs/l1_ctrl_551009.log 2>&1
