#!/bin/bash
# NEG experiments, N = 2^13 (key-switch authorization geometry), adversarial position sets
cd /tmp/claude-0/s/819529963963/scratchpad/rs/mixer
L=logs/neg13.log
( ./mx logn=13 seed=11 pos0=1 pos1=2 dset=512 ;
  ./mx logn=13 seed=11 pos0=1 pos1=2 dset=512 deadword=35,3 ;
  ./mx logn=13 seed=11 pos0=1 pos1=2 dset=512 deadword=35,3 dataword=35,3 ;
  ./mx logn=13 seed=12 pos0=1 pos1=2 dset=512 deadallin=35 ;
  ./mx logn=13 seed=13 pos0=1 pos1=2 dset=512 deadword=36,3 ;
  ./mx logn=13 seed=14 pos0=1 pos1=2 dset=512 deadword=35,0 ;
  ./mx logn=13 seed=15 pos0=2 pos1=2 dset=512 deadword=35,5 ;
  ./mx logn=13 seed=16 pos0=0 pos1=2 dset=512 deadword=35,3 ;
  ./mx logn=13 seed=17 pos0=1 pos1=0 dset=512 deadword=35,3 ;
  ./mx logn=13 seed=18 pos0=1 pos1=2 dset=512 priv=1280 ) > $L 2>&1
echo done >> $L
