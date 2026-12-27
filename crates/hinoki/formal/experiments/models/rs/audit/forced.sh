#!/bin/bash
cd /tmp/claude-0/s/819529963963/scratchpad/rs/audit/build
L=../logs
r(){ echo "## rforce $*"; ./rforce "$@" 2>&1 | grep -v '^\[' ; }
( r n=16 data=30916 exact=1 seed=2712261 dead=8
  r n=16 data=30916 exact=1 seed=2712262 deadsame=8 q=1
  r n=16 data=62280 exact=1 seed=2712263 dead=40
  r n=16 data=30916 exact=1 seed=2712264 pos=20 posarg=2 capb=2 capn=128
  r n=16 data=30916 exact=1 seed=2712264 pos=20 posarg=2 capb=2 capn=127
  r n=16 data=30916 exact=1 seed=2712265 pos=20 posarg=2 capb=2 capn=32 bool0=96
  r n=16 data=30916 exact=1 seed=2712265 pos=20 posarg=2 capb=2 capn=31 bool0=96
  r n=13 data=3692 exact=1 seed=2712266 pos=30 posarg=2 posarg2=32 wordcap=2 wordblock=60 wordlq=3
  r n=13 data=3692 exact=1 seed=2712266 pos=30 posarg=2 posarg2=32 wordcap=2 wordblock=60 wordlq=3 wordn=15
  r n=13 data=3692 exact=1 seed=2712267 pos=30 posarg=5 posarg2=32 wordcap=5 wordblock=35 wordlq=3 q=1
) > $L/forced_a.log 2>&1 &
( r n=17 data=114581 exact=1 seed=2712271 dead=8
  r n=17 data=69332 exact=1 seed=2712272 deadsame=8 q=1
  r n=17 data=114581 exact=1 seed=2712273 pos=20 posarg=2 capb=2 capn=32 bool0=96
  r n=17 data=114581 exact=1 seed=2712273 pos=20 posarg=2 capb=2 capn=31 bool0=96
  r n=17 data=69332 exact=1 seed=2712274 pos=20 posarg=4 capb=4 capn=128
) > $L/forced_b.log 2>&1 &
wait
