#!/bin/bash
# reduced forced battery for a further geometry; args: tag "geometry args"
cd /tmp/claude-0/s/819529963963/scratchpad/rs/force
tag=$1; G="$2"; L=logs/forceS_$tag.log; : > $L
r(){ echo "### $*" >> $L; ./force2 $G exact=1 "$@" 2>&1 | grep -vE "^#" >> $L; }
s=9500
r seed=$((s++)) dead=1
r seed=$((s++)) dead=20
r seed=$((s++)) deadsame=8
r seed=$((s++)) tj=20 tt=19 tmode=2
r seed=$((s++)) blkj=20 blkt=21
r seed=$((s++)) pos=20 posarg=2 capb=2 capn=128
r seed=$((s++)) pos=20 posarg=2 capb=2 capn=127
r seed=$((s++)) pos=23 posarg=3 capb=2 capn=128
r seed=$((s++)) pos=20 posarg=2 bool0=96 capb=2 capn=32
r seed=$((s++)) pos=20 posarg=2 bool0=96 capb=2 capn=31
r seed=$((s++)) pos=20 posarg=1 bool0=120 capb=1 capn=8
r seed=$((s++)) pos=20 posarg=1 bool0=120 capb=1 capn=7
for p in 2 3 7 11 17 19 21 22 24; do r seed=$((s++)) pos=$p; done
r seed=$((s++)) pos=19 dead=20
echo DONE >> $L
