#!/bin/bash
# bulk: the cheaper certificate (fast=1) on 12 honest transcripts + 10 forced position sets (trial 0) per geometry
. /tmp/claude-0/s/819529963963/scratchpad/cv/geoms/geo.sh
BIN2=/tmp/claude-0/s/819529963963/scratchpad/cv/geoms/tgt2/release/hinoki-rank-experiment
export RAYON_NUM_THREADS=4
FORCE="low,low0,alias0,alias1,octet,block,coset,fibre,lo15of16,rnd7of8+l1"
run() { tag=$1; seed=$2; shift 2; echo "\$ mode=x6-run $* seed=$seed trials=12 fast=1 force=$FORCE force_trials=1" > $L/fast_$tag.log
  $BIN2 mode=x6-run "$@" seed=$seed trials=12 fast=1 force=$FORCE force_trials=1 >> $L/fast_$tag.log 2>&1; echo "EXIT $?" >> $L/fast_$tag.log; }
run js2 9101 $JS
run ksv17 9401 $KSV
run pay16 9201 $PAY
run k69 9301 $K69
run ks13 9001 $KS
echo done > $L/queueC.done
