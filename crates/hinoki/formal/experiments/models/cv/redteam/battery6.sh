#!/bin/bash
B=/tmp/claude-0/s/819529963963/scratchpad/r3k/run/tgt-h3072/release/hinoki-rank-experiment
L=/tmp/claude-0/s/819529963963/scratchpad/cv/redteam/logs/battery6.log
: > $L
G16="packed_log=16 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3"
G17="packed_log=17 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3"
G13="packed_log=13 rates=4,7 slacks=12,11 query_work=13 second_fold_log=3"
run(){ echo "## $*" >> $L; $B mode=r3-inst "$@" 2>&1 | grep -E "^policy|inst trial|rows=|L0:|L1:|TOTAL" | cut -c1-330 >> $L; }
s=9800
for geo in "$G16 data_words=30916" "$G16 data_words=62280" "$G13 data_words=3692" "$G17 data_words=114581"; do
 for X in "fold0=1111 fold1=111 pos0=0" "fold0=1111 fold1=111 pos0=0-32*32" "fold0=1111 fold1=111 pos1=0" "pos0=0 pos1=0" "pos0=0-32*32 pos1=0-16*16"; do
  s=$((s+1)); run $geo seed=$s q=random $X
 done
done
echo DONE >> $L
