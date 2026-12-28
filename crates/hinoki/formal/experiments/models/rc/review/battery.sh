#!/bin/bash
# REVIEW battery: harness check E (rc.rs) against my own kernel computation (k/kchk) on dumps.
cd /tmp/claude-0/s/819529963963/scratchpad/rc/review
KS="packed_log=13 rates=4,7 query_work=13 second_fold_log=3 slacks=12,11 data_words=3692"
BG="packed_log=15 rates=6,8 query_work=18 second_fold_log=3 slacks=14,10"
one() { # id build mode geom-args...
  id=$1; b=$2; mode=$3; shift 3
  out=$(RC_DUMP=dump/$id RAYON_NUM_THREADS=1 t$b/release/hinoki-rank-experiment mode=$mode "$@" trials=1 exact=1 rank=0 dir=0 2>&1 | grep "EXACT\|panicked" | cut -c1-260)
  if [ -f dump/$id.0.bin ]; then
    k=$(k/kchk dump/$id.0.bin dump/$id.0.msg 2>&1)
  else k="NO DUMP"; fi
  rm -f dump/$id.0.bin dump/$id.0.msg
  echo "[$id] t$b $mode $* || $out || $k"
}
export -f one; export KS BG
