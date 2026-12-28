#!/bin/bash
# tiny / unit-test / near-capacity geometries on the crate's own code at PAD_WORDS = 2048 (harness built from HEAD sources), honest transcripts, q = 0
cd /tmp/claude-0/s/819529963963/scratchpad/rc/redteam
B=/tmp/claude-0/s/819529963963/scratchpad/rp/impl/tgt-h2048/release/hinoki-rank-experiment
export RAYON_NUM_THREADS=1
i=0
while read -r tag args; do [ -z "$tag" ] && continue; i=$((i+1));
  timeout 1500 $B mode=x6-run $args seed=$((28121000+i)) trials=2 q=zero force= force_trials=1 full_rank_trials=2 > logs/T_$tag.log 2>&1; echo "EXIT $?" >> logs/T_$tag.log
done <<'L'
t12_d1_68       packed_log=10 rates=6,8 slacks=14,10 query_work=18 data_words=1
t12_d1000_68    packed_log=10 rates=6,8 slacks=14,10 query_work=18 data_words=1000
t12_d2048_68    packed_log=10 rates=6,8 slacks=14,10 query_work=18 data_words=2048
t12_d100_47     packed_log=10 rates=4,7 slacks=12,11 query_work=13 data_words=100
t12_d2048_47    packed_log=10 rates=4,7 slacks=12,11 query_work=13 data_words=2048
t13_d2049_47    packed_log=10 rates=4,7 slacks=12,11 query_work=13 data_words=2049
t13_d6144_47    packed_log=10 rates=4,7 slacks=12,11 query_work=13 data_words=6144
t13_d6144_68    packed_log=10 rates=6,8 slacks=14,10 query_work=18 data_words=6144
t12_d2048_68ns  packed_log=10 rates=6,8 slacks=none query_work=18 data_words=2048
t12_d2048_67f4  packed_log=10 rates=6,7 slacks=none second_fold_log=4 query_work=18 data_words=2048
t14_d14336_47   packed_log=10 rates=4,7 slacks=12,11 query_work=13 data_words=14336
t16_d62280_68   packed_log=15 rates=6,8 slacks=14,10 query_work=18 data_words=62280
t16_d63488_68   packed_log=15 rates=6,8 slacks=14,10 query_work=18 data_words=63488
t15_d30100_68   packed_log=15 rates=6,8 slacks=14,10 query_work=18 data_words=30100
t16_d33427_67f4 packed_log=16 rates=6,7 slacks=none second_fold_log=4 query_work=18 data_words=33427
L
echo done > logs/T.done
