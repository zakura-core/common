#!/bin/bash
# all mixed coordinates forced onto the pads [0,t): generic challenges, random positions. args: tag "geometry args" NMB t...
cd /tmp/claude-0/s/819529963963/scratchpad/rs/force
tag=$1; G="$2"; nmb=$3; shift 3; L=logs/forceP_$tag.log; : > $L
r(){ echo "### $*" >> $L; ./force2 $G exact=1 "$@" 2>&1 | grep -vE "^#" >> $L; }
s=9800
for t in "$@"; do r seed=$((s++)) capblocks=$nmb capn=128 capset=$t ns=1024; done
echo DONE >> $L
