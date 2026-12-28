#!/bin/bash
# level-1 floor mechanism under rule P_80: 6 (5) opened level-0 positions in each of the low octets, level-1 honest
H=/tmp/claude-0/s/819529963963/scratchpad/rp/hybrid
B=$H/tgt-p80/release/hinoki-rank-experiment
export RAYON_NUM_THREADS=1
run() { tag=$1; shift
  d=$H/dump/$tag; mkdir -p $d
  $B mode=x5-run "$@" trials=1 first=0 dump=1 out=$d force=lo6of8,lo5of8 force_trials=1 >> $H/logs/run/$tag.rust.log 2>&1
  echo "EXIT $?" >> $H/logs/run/$tag.rust.log
  for f in $d/*lo*of8.bin; do $H/c/rk $f 1280 0 > $H/logs/rk/${tag}_$(basename $f .bin).log 2>&1; done
  rm -f $d/*.bin $d/*.hdr
}
run floor13 packed_log=13 rates=4,7 slacks=12,11 query_work=13 second_fold_log=3 data_words=3692 seed=9601
run floor16 packed_log=15 data_words=30916 seed=9602
run floor17 packed_log=15 data_words=114581 seed=9603
echo done > $H/logs/floor.done
