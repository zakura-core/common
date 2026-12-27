#!/bin/bash
# margins (trial 0 of another seed) and structured q
. /tmp/claude-0/s/819529963963/scratchpad/cv/geoms/geo.sh
export RAYON_NUM_THREADS=4
mar() { tag=$1; seed=$2; fams=$3; shift 3; echo "\$ mode=x6-run $* seed=$seed trials=1 margin=$fams margin_trials=1 margin_cap=420" > $L/margin_$tag.log
  $BIN mode=x6-run "$@" seed=$seed trials=1 margin=$fams margin_trials=1 margin_cap=420 full_rank_trials=0 margin_exact=$ME >> $L/margin_$tag.log 2>&1; echo "EXIT $?" >> $L/margin_$tag.log; }
qv() { tag=$1; seed=$2; q=$3; n=$4; shift 4; echo "\$ mode=x6-run $* seed=$seed trials=$n q=$q force=low,ch:x1 force_trials=1" > $L/q${q}_$tag.log
  $BIN mode=x6-run "$@" seed=$seed trials=$n q=$q force=low,ch:x1 force_trials=1 full_rank_trials=0 >> $L/q${q}_$tag.log 2>&1; echo "EXIT $?" >> $L/q${q}_$tag.log; }
ME=1; mar ks13 8001 l0rand,l0low,l0block,l0coset,l0high,l1rand,l1low,mix $KS
ME=0; mar js2 8101 l0rand,l0low,l0block,l0coset,l1rand,mix $JS
mar ksv17 8401 l0rand,l0low,l1rand,mix $KSV
for g in "ks13 $KS" "js2 $JS" "ksv17 $KSV" "pay16 $PAY" "k69 $K69"; do set -- $g; tag=$1; shift
  qv $tag 8501 eq 3 "$@"; qv $tag 8502 unit 1 "$@"; qv $tag 8503 zero 1 "$@"; done
mar pay16 8201 l0rand,l0low,l1rand,mix $PAY
mar k69 8301 l0rand,l1rand,mix $K69
echo done > $L/queueB.done
