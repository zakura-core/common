#!/bin/bash
cd /tmp/claude-0/s/819529963963/scratchpad/rc/redteam
B=/tmp/claude-0/s/819529963963/scratchpad/rp/impl/tgt-h2048/release/hinoki-rank-experiment
export RAYON_NUM_THREADS=1
i=50
while read -r tag args; do [ -z "$tag" ] && continue; i=$((i+1));
  timeout 2400 $B mode=x6-run $args seed=$((28121000+i)) trials=2 q=zero force= force_trials=1 full_rank_trials=2 > logs/T_$tag.log 2>&1; echo "EXIT $?" >> logs/T_$tag.log
done <<'L'
cap16_47_full    packed_log=16 rates=4,7 slacks=12,11 query_work=13 data_words=63488
cap17_68_full    packed_log=17 rates=6,8 slacks=14,10 query_work=18 data_words=129024
cap17_47_try     packed_log=17 rates=4,7 slacks=12,11 query_work=13 data_words=129024
cap16_47_62280   packed_log=16 rates=4,7 slacks=12,11 query_work=13 data_words=62280
L
echo done > logs/T2.done
