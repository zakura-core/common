#!/bin/bash
# real-prover transcripts at N = 2^13 (key-switch authorization geometry), q = 0: rule-P build and stock 3,072-pad build of the replay harness
. /tmp/claude-0/s/819529963963/scratchpad/rp/impl/scripts/geo.sh
export RAYON_NUM_THREADS=1
D=/tmp/claude-0/s/819529963963/scratchpad/rc/cheap; mkdir -p $D/dump
for i in 1 2 3 4 5 6; do for tag in p s; do
  if [ $tag = p ]; then BIN=$BINP; else BIN=$BIN3; fi
  rm -f $D/dump/*.bin
  $BIN mode=x5-run $KS seed=$((28129900+10*i)) trials=1 q=zero out=$D/dump dump=1 > $D/logs/pdump_${tag}_$i.log 2>&1
  for f in $D/dump/*honest.bin; do echo "## build=$tag seed=$((28129900+10*i))"; $D/rc13 mode=dump file=$f; done
done; done
rm -f $D/dump/*.bin
