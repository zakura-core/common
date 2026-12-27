#!/bin/bash
# j whole mixed blocks forced onto j+1 (or t) pads, generic challenges and positions
cd /tmp/claude-0/s/819529963963/scratchpad/rs/force
tag=$1; G="$2"; shift 2; L=logs/forceT_$tag.log; : > $L
r(){ echo "### $*" >> $L; ./force2 $G exact=1 ns=1024 "$@" 2>&1 | grep -vE "^#" >> $L; }
s=9900
for spec in "$@"; do j=${spec%,*}; t=${spec#*,}; r seed=$((s++)) blkj=$j blkt=$t; done
echo DONE >> $L
