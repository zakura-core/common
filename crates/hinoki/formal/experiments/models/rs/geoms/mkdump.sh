#!/bin/bash
BIN=/tmp/claude-0/s/819529963963/scratchpad/cv/geoms/tgt/release/hinoki-rank-experiment
export RAYON_NUM_THREADS=1
timeout 3000 $BIN mode=x4-dump out=/tmp/claude-0/s/819529963963/scratchpad/rs/geoms/dump packed_log=13 rates=4,7 slacks=12,11 query_work=13 second_fold_log=3 data_words=3692 seed=8801 trials=1 > /tmp/claude-0/s/819529963963/scratchpad/rs/geoms/logs/dump_ks13.log 2>&1
timeout 3000 $BIN mode=x4-dump out=/tmp/claude-0/s/819529963963/scratchpad/rs/geoms/dump packed_log=17 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3 data_words=69332 seed=8802 trials=1 > /tmp/claude-0/s/819529963963/scratchpad/rs/geoms/logs/dump_k69.log 2>&1
