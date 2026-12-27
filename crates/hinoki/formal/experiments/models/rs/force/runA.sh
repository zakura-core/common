#!/bin/bash
# forced pad-selection events, generic challenges, random positions; args: tag "geometry args"
cd /tmp/claude-0/s/819529963963/scratchpad/rs/force
tag=$1; G="$2"; L=logs/forceA_$tag.log; : > $L
r(){ echo "### $*" >> $L; ./force2 $G exact=1 "$@" 2>&1 | grep -vE "^#" >> $L; }
s=7000
for d in 1 2 5 20; do r seed=$((s++)) dead=$d; done
r seed=$((s++)) deadsame=8
r seed=$((s++)) deadsame=8 dead=0 pos=2
r seed=$((s++)) dead=20 pos=17
r seed=$((s++)) tj=1 tt=1 tmode=2
r seed=$((s++)) tj=2 tt=1 tmode=1
r seed=$((s++)) tj=8 tt=1 tmode=1
r seed=$((s++)) tj=8 tt=2 tmode=1
r seed=$((s++)) tj=5 tt=5 tmode=0
r seed=$((s++)) tj=5 tt=4 tmode=2
r seed=$((s++)) tj=20 tt=20 tmode=0
r seed=$((s++)) tj=20 tt=19 tmode=2
r seed=$((s++)) tj=20 tt=2 tmode=2
r seed=$((s++)) blkj=1 blkt=2
r seed=$((s++)) blkj=2 blkt=3
r seed=$((s++)) blkj=5 blkt=6
r seed=$((s++)) blkj=20 blkt=21
r seed=$((s++)) blkj=20 blkt=21 q=1
r seed=$((s++)) dead=20 q=1
echo DONE >> $L
