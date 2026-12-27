#!/bin/bash
# position families with honest pad selection and generic challenges (exact path); args: tag "geometry args"
cd /tmp/claude-0/s/819529963963/scratchpad/rs/force
tag=$1; G="$2"; L=logs/forceG_$tag.log; : > $L
r(){ echo "### $*" >> $L; ./force2 $G exact=1 "$@" 2>&1 | grep -vE "^#" >> $L; }
s=9000
for p in 1 2 3 4 5 6 7 9 10 11 12 17 18 19 21 22 24; do r seed=$((s++)) pos=$p; done
r seed=$((s++)) pos=2 dead=20
r seed=$((s++)) pos=19 dead=20
r seed=$((s++)) pos=17 deadsame=8
r seed=$((s++)) pos=11 blkj=5 blkt=6
r seed=$((s++)) pos=2 q=1
r seed=$((s++)) pos=19 q=1
r seed=$((s++)) pos=21 q=1
echo DONE >> $L
