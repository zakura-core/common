#!/bin/bash
# mini forced battery; args: tag "geometry args"
cd /tmp/claude-0/s/819529963963/scratchpad/rs/force
tag=$1; G="$2"; L=logs/forceM_$tag.log; : > $L
r(){ echo "### $*" >> $L; ./force2 $G exact=1 "$@" 2>&1 | grep -vE "^#" >> $L; }
s=9700
r seed=$((s++)) dead=20
r seed=$((s++)) blkj=20 blkt=21
r seed=$((s++)) pos=20 posarg=2 capb=2 capn=128
r seed=$((s++)) pos=20 posarg=2 capb=2 capn=127
r seed=$((s++)) pos=19 dead=5
r seed=$((s++)) pos=21
echo DONE >> $L
