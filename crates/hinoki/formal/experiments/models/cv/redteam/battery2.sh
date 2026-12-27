#!/bin/bash
B=/tmp/claude-0/s/819529963963/scratchpad/r3k/run/tgt-h3072/release/hinoki-rank-experiment
L=/tmp/claude-0/s/819529963963/scratchpad/cv/redteam/logs/battery2.log
: > $L
G16="packed_log=16 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3"
G17="packed_log=17 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3"
G13="packed_log=13 rates=4,7 slacks=12,11 query_work=13 second_fold_log=3"
run(){ echo "## $*" >> $L; $B mode=r3-inst "$@" 2>&1 | grep -E "^policy|inst trial|rows=|L0:|L1:|TOTAL" | cut -c1-330 >> $L; }
s=9200
# (e) which part of the malicious configuration is needed (pay16: data in low coefficients)
for X in "fold0=1111 pos1=0-32*28" "fold0=1111 pos0=128-256*38" "fold0=1111 pos1=0-32*20" "fold0=1111 pos1=0-32*24" "fold0=1111 pos1=0-32*26" "fold0=111r pos1=0-32*28" "fold0=r111 pos1=0-32*28" "fold0=0111 pos1=0-32*28" "fold0=1111 pos1=0-64*28" "fold0=rrrr fold1=111 pos0=0-256*38 pos1=0-32*28"; do
  s=$((s+1)); run $G16 data_words=62280 seed=$s q=random $X
done
# other geometries: generic challenges with adversarial positions, and boolean folds with the worst low positions
for geo in "$G16 data_words=30916" "$G16 data_words=51931" "$G17 data_words=114581" "$G17 data_words=69332" "$G13 data_words=3692" "$G16 data_words=62280"; do
  for X in "pos0=rand pos1=rand" "pos0=0-256*38 pos1=0-32*28" "pos0=0-128*38 pos1=0-16*16" "pos0=0-8*8 pos1=0.1" "pos0=0-1024*38 pos1=0-128*28" "fold0=1111 fold1=111" "fold0=1111 fold1=111 pos0=0-256*38 pos1=0-32*28" "fold0=1111 pos1=0-32*28" "fold0=1111 fold1=111 pos0=0-2048*38 pos1=0-256*28"; do
    s=$((s+1)); run $geo seed=$s q=random $X
  done
done
echo DONE >> $L
