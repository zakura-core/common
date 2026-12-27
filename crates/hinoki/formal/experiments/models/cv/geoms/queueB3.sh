#!/bin/bash
. /tmp/claude-0/s/819529963963/scratchpad/cv/geoms/geo.sh
export RAYON_NUM_THREADS=4
while kill -0 6799 2>/dev/null; do sleep 5; done
echo "EXIT 0 (queueB2.sh replaced by queueB3.sh)" >> $L/margin_js2.log
mar() { tag=$1; seed=$2; fams=$3; ME=$4; shift 4; echo "\$ mode=x6-run $* seed=$seed trials=1 margin=$fams margin_trials=1 margin_cap=420 margin_exact=$ME" >> $L/margin_$tag.log
  $BIN mode=x6-run "$@" seed=$seed trials=1 margin=$fams margin_trials=1 margin_cap=420 full_rank_trials=0 margin_exact=$ME >> $L/margin_$tag.log 2>&1; echo "EXIT $?" >> $L/margin_$tag.log; }
qv() { tag=$1; seed=$2; q=$3; n=$4; f=$5; shift 5; echo "\$ mode=x6-run $* seed=$seed trials=$n q=$q force=$f force_trials=1" > $L/q${q}_$tag.log
  $BIN mode=x6-run "$@" seed=$seed trials=$n q=$q force=$f force_trials=1 full_rank_trials=0 >> $L/q${q}_$tag.log 2>&1; echo "EXIT $?" >> $L/q${q}_$tag.log; }
mar pay16 8201 l0rand,l1rand 0 $PAY
for g in "ks13 $KS" "js2 $JS"; do set -- $g; tag=$1; shift
  qv $tag 8501 eq 1 low "$@"; qv $tag 8502 unit 1 "" "$@"; qv $tag 8503 zero 1 "" "$@"; done
mar ks13 8001 l0rand 1 $KS
mar ksv17 8401 l0rand 0 $KSV
qv pay16 8501 eq 1 "" $PAY
qv ksv17 8501 eq 1 "" $KSV
echo done > $L/queueB.done
