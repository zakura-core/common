#!/bin/bash
# Round-3 battery, third part: runs after battery2.
cd /home/user/common/crates/hinoki/formal/experiments/rank
while [ ! -f /tmp/claude-0/s/819529963963/scratchpad/hall/lab/battery2.done ]; do sleep 5; done
B=./target/release/hinoki-rank-experiment
L=logs
i(){ $B mode=r3-inst "$@" 2>&1; }
# boolean folds against low positions; identities with q != 0
{ BF="fold0=1111 fold1=111"
  i seed=3700 $BF pos0=0; i seed=3701 $BF pos1=0; i seed=3702 $BF pos1=1
  for k in 2 4 5 6; do i seed=371$k $BF pos0=0-8*$k; done
  for k in 4 5; do i seed=372$k fold0=0000 fold1=000 pos0=0-8*$k; i seed=373$k fold0=bbbb fold1=bbb pos0=0-8*$k; done
  i seed=3740 $BF fill0=0-128 fill1=0-256; i seed=3741 $BF fill0=128-256; i seed=3742 $BF fill1=16-48
  i seed=3750 q=random pos0=0-16*7 pos1=1; i seed=3751 q=random pos0=0-8*8; i seed=3752 q=random pos0=0-8*3 pos1=0; i seed=3753 q=random pos0=0-8*7
} > $L/r3_spec_boolean_low_positions_seed3700.log
# transversals
t(){ $B mode=r3-trans "$@" 2>&1; }
{ t seed=3800 trials=2 sigma=pads,lane:0,mixrand,greedypad,exchangepad,exchange rows=200 lowrows=64
  t seed=3801 trials=2 fold0=bbbb fold1=bbb sigma=pads,greedypad,exchangepad,exchange rows=200 lowrows=64
  t seed=3802 trials=1 pos0=0-8*6 sigma=exchangepad rows=100 lowrows=64
  t seed=3803 trials=1 pos0=0-8*7 sigma=exchangepad rows=100 lowrows=64
  t seed=3804 trials=1 pi=collide sigma=exchangepad rows=100 lowrows=64
} > $L/r3_trans_seed3800.log
echo done > /tmp/claude-0/s/819529963963/scratchpad/hall/lab/battery3.done
