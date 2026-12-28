#!/bin/bash
cd /tmp/claude-0/s/819529963963/scratchpad/rc/exact
RAYON_NUM_THREADS=1 nice -n 3 tdp80b/release/hinoki-rank-experiment mode=rc-real packed_log=13 rates=4,7 query_work=13 second_fold_log=3 data_words=3692 slacks=12,11 trials=400 seed=5000 exact=0 rank=0 dir=0 reserve=1 subsets=4:24,4:28 > logs/reserve_p80_3692_400.log 2>&1
RAYON_NUM_THREADS=1 nice -n 3 tdp80b/release/hinoki-rank-experiment mode=rc-real packed_log=15 rates=6,8 query_work=18 second_fold_log=3 slacks=14,10 data_words=30916 trials=3 seed=1611 exact=1 rank=0 dir=0 reserve=1 > logs/reserve_p80_30916.log 2>&1
RAYON_NUM_THREADS=1 nice -n 3 tdp80b/release/hinoki-rank-experiment mode=rc-real packed_log=15 rates=6,8 query_work=18 second_fold_log=3 slacks=14,10 data_words=114581 trials=3 seed=1711 exact=1 rank=0 dir=0 reserve=1 > logs/reserve_p80_114581.log 2>&1
echo done > logs/more.done
