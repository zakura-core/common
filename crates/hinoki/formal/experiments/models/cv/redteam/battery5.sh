#!/bin/bash
B=/tmp/claude-0/s/819529963963/scratchpad/r3k/run/tgt-h3072/release/hinoki-rank-experiment
L=/tmp/claude-0/s/819529963963/scratchpad/cv/redteam/logs/battery5.log
: > $L
G16="packed_log=16 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3"
run(){ echo "## $*" >> $L; $B mode=r3-inst "$@" 2>&1 | grep -E "^policy|inst trial|rows=|L0:|L1:|TOTAL" | cut -c1-330 >> $L; }
s=9700
for X in "fold0=1111 fold1=111" "fold1=111" "fold0=1111" "fold0=1rrr" "fold0=r1rr" "fold0=rr1r" "fold0=rrr1" "fold1=1rr" "fold1=r1r" "fold1=rr1" "fold0=0000 fold1=000" "fold0=bbbb fold1=bbb" "fold1=rr0" "fold1=11r" "fold1=r11" "fold0=rr11" "fold0=11rr"; do
  s=$((s+1)); run $G16 data_words=30916 seed=$s q=random $X
done
for X in "fold0=1111 fold1=111" "fold1=111" "fold0=1111" "fold1=rr1" "fold0=rrr1"; do
  s=$((s+1)); run $G16 data_words=62280 seed=$s q=random $X
  s=$((s+1)); run $G16 data_words=30916 seed=$s q=zero $X
done
echo DONE >> $L
