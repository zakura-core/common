#!/bin/bash
# Real-proof batteries: the crate's commit/prove/verify (random D, q), verifier replay, exact check.
cd /tmp/claude-0/s/819529963963/scratchpad/rc/exact
KS="packed_log=13 rates=4,7 query_work=13 second_fold_log=3 slacks=12,11"
BG="packed_log=15 rates=6,8 query_work=18 second_fold_log=3 slacks=14,10"
run() { # cfg tag args...
  cfg=$1; tag=$2; shift 2
  nice -n 5 t$cfg/release/hinoki-rank-experiment mode=rc-real "$@" > logs/real_${cfg}_${tag}.log 2>&1
}
for cfg in p80 3072 2048; do run $cfg 3692 $KS data_words=3692 trials=30 seed=1301 ref=6 validate=2 exact=1 rank=1 dir=1; done
for cfg in p80 3072 2048; do run $cfg 30916 $BG data_words=30916 trials=30 seed=1601 ref=2 validate=1 exact=1 rank=0 dir=0; done
for cfg in p80 3072 2048; do run $cfg 114581 $BG data_words=114581 trials=30 seed=1701 ref=1 validate=1 exact=1 rank=0 dir=0; done
for cfg in p80 3072 2048; do
  run $cfg 62280 $BG data_words=62280 trials=8 seed=1602 ref=1 exact=1 rank=1 dir=1
  run $cfg 69332 $BG data_words=69332 trials=8 seed=1702 ref=0 exact=1 rank=1 dir=1
  run $cfg 34525 $BG data_words=34525 trials=4 seed=1603 exact=1 rank=0 dir=0
  run $cfg 51931 $BG data_words=51931 trials=4 seed=1604 exact=1 rank=0 dir=0
  run $cfg 100656 $BG data_words=100656 trials=4 seed=1703 exact=1 rank=0 dir=0
done
echo done > logs/battery.done
