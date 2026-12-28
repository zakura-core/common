#!/bin/bash
cd /tmp/claude-0/s/819529963963/scratchpad/rc/exact
KS="packed_log=13 rates=4,7 query_work=13 second_fold_log=3 slacks=12,11 data_words=3692"
BG="packed_log=15 rates=6,8 query_work=18 second_fold_log=3 slacks=14,10"
P="tdp80/release/hinoki-rank-experiment mode=rc-synth $KS trials=1 ref=1 reserve=1"
(
$P seed=78 force=blocks:7:8:1280 qr=1
$P seed=79 force=blocks:7:8:1280
$P seed=78 force=blocks:6:7:1280 qr=1
$P seed=78 force=blocks:8:19:1280 qr=1
$P seed=78 force=blocks:8:20:1280 qr=1
$P seed=78 pos1=32-64*32 pos0=0-32*32 qr=1
t3072/release/hinoki-rank-experiment mode=rc-synth $BG data_words=30916 seed=80 trials=1 ref=1 pos0=0-32*32 pi=below:512:1 qr=1 rank=1 dir=1
t3072/release/hinoki-rank-experiment mode=rc-synth $BG data_words=30916 seed=80 trials=1 ref=1 pos0=0-32*32 qr=1 rank=1 dir=1
t2048/release/hinoki-rank-experiment mode=rc-synth $KS seed=81 trials=1 ref=1 pi=collide qr=1
t2048/release/hinoki-rank-experiment mode=rc-synth $KS seed=81 trials=1 ref=1 pos0=0-32*32 pi=below:512:1 qr=1
) 2>&1 | grep --line-buffered "^synth\|panicked" > logs/forced_b.log
echo done >> logs/forced_b.log
