#!/bin/bash
# capture family and controls; args: tag "geometry args" maxb
cd /tmp/claude-0/s/819529963963/scratchpad/rs/force
tag=$1; G="$2"; maxb=$3; L=logs/forceD_$tag.log; : > $L
r(){ echo "### $*" >> $L; ./force2 $G exact=1 "$@" 2>&1 | grep -vE "^#" >> $L; }
s=8000
for b in $(seq 0 $maxb); do
  r seed=$((s++)) pos=20 posarg=$b                         # clear words only
  r seed=$((s++)) pos=20 posarg=$b capb=$b capn=128        # + one captured block
  r seed=$((s++)) pos=20 posarg=$b capb=$b capn=127        # control: 127 of 128 lanes
  r seed=$((s++)) pos=0 capb=$b capn=128                   # control: block captured, positions random
  if [ $b -ge 1 ]; then r seed=$((s++)) pos=23 posarg=$(( (1<<b) - 1 )) capb=$b capn=128; fi  # control: one clear position missing
done
r seed=$((s++)) pos=20 posarg=2 capb=2 capn=128 capblocks=3
r seed=$((s++)) pos=20 posarg=2 capb=2 capn=128 q=1
# Boolean level-1 folds: x5=x6=0 (final word = quarter block, lanes 0..31), x4=x5=x6=0 (one word, lanes 0..15), x6=0 (half block)
r seed=$((s++)) pos=20 posarg=2 bool0=96
r seed=$((s++)) pos=20 posarg=2 bool0=96 capb=2 capn=32
r seed=$((s++)) pos=20 posarg=2 bool0=96 capb=2 capn=31
r seed=$((s++)) pos=20 posarg=1 bool0=112 capb=1 capn=16
r seed=$((s++)) pos=20 posarg=1 bool0=112 capb=1 capn=15
r seed=$((s++)) pos=20 posarg=3 bool0=64 capb=3 capn=64
r seed=$((s++)) pos=20 posarg=3 bool0=64 capb=3 capn=63
r seed=$((s++)) pos=0 bool0=112 capb=1 capn=16
r seed=$((s++)) pos=20 posarg=1 capb=1 capn=16           # word captured in clear pads, generic challenges
r seed=$((s++)) pos=20 posarg=2 capb=2 capn=64           # half block captured, generic challenges
r seed=$((s++)) pos=0 bool0=112                          # three Boolean folds alone
r seed=$((s++)) pos=0 bool1=112
r seed=$((s++)) pos=0 bool0=126 bool1=1                  # all seven Boolean, positions random
r seed=$((s++)) pos=20 posarg=0 bool0=126 bool1=1        # all seven Boolean, level-0 position 0 (L1 of clearview)
echo DONE >> $L
