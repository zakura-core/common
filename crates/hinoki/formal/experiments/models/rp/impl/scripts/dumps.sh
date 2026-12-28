#!/bin/bash
# prover dumps under rule P (x5-run), then the row model against the dump, entry by entry (rforceP dump=.. res=1280)
. /tmp/claude-0/s/819529963963/scratchpad/rp/impl/scripts/geo.sh
export RAYON_NUM_THREADS=1
mkdir -p $R/dump; cd $R/dump
i=0
for spec in "ks13|$KS|zero" "ks13|$KS|random" "js2|$JS|zero" "js2|$JS|random" "orc|$ORC|random" "sap|$SAP|zero" "pay16|$PAY|random" "k69|$K69|zero" "p100|$P100|random" "ksv17|$KSV|random" "ksv17|$KSV|zero"; do
  i=$((i+1)); tag=${spec%%|*}; rest=${spec#*|}; cfg=${rest%|*}; q=${rest##*|}
  rm -f $R/dump/*.bin
  $BINP mode=x5-run $cfg seed=$((2712500+i)) trials=1 q=$q out=$R/dump dump=1 > $R/logs/dump_${i}_$tag.log 2>&1
  for f in $R/dump/*honest.bin; do echo "## $tag q=$q seed=$((2712500+i)) $(basename $f)"; $R/model/rforceP dump=$f res=1280 2>&1 | grep -v '^\['; done >> $R/logs/validate_p.log 2>&1
done
rm -f $R/dump/*.bin; echo done > $R/logs/dumps.done
