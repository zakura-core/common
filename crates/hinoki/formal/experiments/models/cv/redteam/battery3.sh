#!/bin/bash
# importance sampling of honest-looking position sets with a few low positions, generic challenges, real pi (one mixer seed per run)

B=/tmp/claude-0/s/819529963963/scratchpad/r3k/run/tgt-h3072/release/hinoki-rank-experiment
L=/tmp/claude-0/s/819529963963/scratchpad/cv/redteam/logs/battery3.log
: > $L
G16="packed_log=16 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3"
G13="packed_log=13 rates=4,7 slacks=12,11 query_work=13 second_fold_log=3"
run(){ echo "## $*" >> $L; $B mode=r3-inst "$@" 2>&1 | grep -E "^policy|inst trial|rows=|L0:|L1:|TOTAL" | cut -c1-330 >> $L; }
s=9400
for rep in 1 2; do
 for X in "pos0=0-256*2 pos1=0-32*1" "pos0=0-256*4 pos1=0-32*2" "pos0=0-256*8 pos1=0-32*4" "pos0=128-256*12 pos1=16-32*8" "pos0=0-16*3 pos1=0.1.2" "pos0=0-256*16 pos1=0-32*12" "pos0=rand pos1=rand"; do
  s=$((s+1)); run $G16 data_words=62280 seed=$s q=random $X
  s=$((s+1)); run $G13 data_words=3692 seed=$s q=random $X
 done
done
for X in "pos0=0-512*58 pos1=0-64*33" "pos0=0-256*58 pos1=0-32*30" "fold0=1111 fold1=111 pos0=0-512*58 pos1=0-64*33" "fold0=1111 fold1=111"; do
  s=$((s+1)); run $G13 data_words=3692 seed=$s q=random $X
done
echo DONE >> $L
