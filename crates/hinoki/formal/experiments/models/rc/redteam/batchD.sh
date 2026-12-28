#!/bin/bash
# differential test at PAD_WORDS = 2048 (never validated before): executing prover (harness built from HEAD) dumps its matrix pads -> view;
# the C row model generalised to PADS = 2048 (rf.c, -DPADS_=2048) rebuilds it from the public datum only; entry-by-entry comparison + ranks
cd /tmp/claude-0/s/819529963963/scratchpad/rc/redteam
. /tmp/claude-0/s/819529963963/scratchpad/rp/impl/scripts/geo.sh
B=/tmp/claude-0/s/819529963963/scratchpad/rp/impl/tgt-h2048/release/hinoki-rank-experiment
export RAYON_NUM_THREADS=1; D=$PWD/dump; mkdir -p $D; i=0; : > logs/D_validate2048.log
for spec in "ks13|$KS|zero" "ks13|$KS|random" "js2|$JS|zero" "pay16|$PAY|random" "ksv17|$KSV|zero" "k69|$K69|random"; do
  i=$((i+1)); tag=${spec%%|*}; rest=${spec#*|}; cfg=${rest%|*}; q=${rest##*|}; rm -f $D/*.bin
  $B mode=x5-run $cfg seed=$((28122000+i)) trials=1 q=$q out=$D dump=1 > logs/D_dump_${i}_$tag.log 2>&1
  for f in $D/*honest.bin; do echo "## $tag q=$q seed=$((28122000+i)) $(basename $f)"; ./rf2048 dump=$f 2>&1 | grep -v '^\['; done >> logs/D_validate2048.log 2>&1
done
rm -f $D/*.bin; echo done > logs/D.done
