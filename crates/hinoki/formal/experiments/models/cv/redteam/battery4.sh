#!/bin/bash

B=/tmp/claude-0/s/819529963963/scratchpad/r3k/run/tgt-h3072/release/hinoki-rank-experiment
L=/tmp/claude-0/s/819529963963/scratchpad/cv/redteam/logs/battery4.log
: > $L
G16="packed_log=16 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3"
run(){ echo "## $*" >> $L; $B mode=r3-inst "$@" 2>&1 | grep -E "^policy|inst trial|rows=|L0:|L1:|TOTAL" | cut -c1-330 >> $L; }
s=9600
for X in "fold0=1111 pos0=0-256*4 pos1=0-32*28" "fold0=1111 pos0=0-256*8 pos1=0-32*28" "fold0=1111 pos0=0-256*16 pos1=0-32*28" "fold0=1111 pos0=0-256*20 pos1=0-32*28" "fold0=1111 pos0=0-256*24 pos1=0-32*28" "fold0=1111 pos0=0-256*38 pos1=0-32*24" "fold0=1111 pos0=0-256*38 pos1=0-32*16" "fold0=111r pos0=0-256*38 pos1=0-32*28" "fold0=r111 pos0=0-256*38 pos1=0-32*28" "fold0=11rr pos0=0-256*38 pos1=0-32*28" "fold0=1111 pos0=0-256*38 pos1=0-32*28 scales=rand" ; do
  s=$((s+1)); run $G16 data_words=62280 seed=$s q=random $X
done
echo DONE >> $L
