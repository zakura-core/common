#!/bin/bash
# BEEP-layer clear-view battery at 3,072 pads, real geometries (synthetic-plan lab r3-inst of the rank harness)
B=/tmp/claude-0/s/819529963963/scratchpad/r3k/run/tgt-h3072/release/hinoki-rank-experiment
L=/tmp/claude-0/s/819529963963/scratchpad/cv/redteam/logs/battery1.log
: > $L
G16="packed_log=16 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3"
G17="packed_log=17 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3"
G13="packed_log=13 rates=4,7 slacks=12,11 query_work=13 second_fold_log=3"
run(){ echo "## $*" >> $L; $B mode=r3-inst "$@" 2>&1 | grep -E "^policy|inst trial|rows=|L0:|L1:|TOTAL" | cut -c1-330 >> $L; }
s=9100
for geo in "$G16 data_words=62280" "$G16 data_words=30916" "$G16 data_words=51931" "$G17 data_words=114581" "$G17 data_words=69332" "$G13 data_words=3692"; do
 for q in zero random; do
  # A: generic challenges, adversarial positions
  for P in "pos0=rand pos1=rand" "pos0=128-256*38 pos1=0-32*28" "pos0=0-256*38 pos1=0-32*28" "pos0=0-128*38 pos1=0-16*16" "pos0=0-64*38 pos1=0-32*28" "pos0=256-512*38 pos1=32-64*28" "pos0=0-8*8 pos1=0.1" "pos0=16-32*16 pos1=2.3" "pos0=0-512*38 pos1=0-64*28"; do
   s=$((s+1)); run $geo seed=$s q=$q $P
  done
  # B: boolean folds, random positions and structured positions
  for F in "fold0=1111 fold1=111" "fold0=0000 fold1=000" "fold0=bbbb fold1=bbb" "fold0=1111 fold1=rrr" "fold0=rrrr fold1=111" "fold0=1rrr fold1=rrr" "fold0=rrr1 fold1=rrr"; do
   s=$((s+1)); run $geo seed=$s q=$q $F
   s=$((s+1)); run $geo seed=$s q=$q $F "pos0=128-256*38" "pos1=0-32*28"
  done
 done
done
echo DONE >> $L
