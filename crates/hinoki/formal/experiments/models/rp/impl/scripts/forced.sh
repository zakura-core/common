#!/bin/bash
# forced-failure families: stock candidate list (res=0) against rule P_80 (res=1280), same seeds
cd /tmp/claude-0/s/819529963963/scratchpad/rp/impl/model
L=/tmp/claude-0/s/819529963963/scratchpad/rp/impl/logs
r(){ echo "## rforceP $*"; ./rforceP "$@" 2>&1 | grep -v '^\[' ; }
both(){ r "$@" res=0; r "$@" res=1280; }
( SHP="n=13 data=3692 exact=1 pos=30 posarg2=32"
  both $SHP seed=2712301 posarg=2 wordcap=2 wordblock=60 wordlq=3
  both $SHP seed=2712302 posarg=0 wordcap=0 wordblock=57 wordlq=6
  both $SHP seed=2712303 posarg=5 wordcap=5 wordblock=35 wordlq=3 q=1
  both n=13 data=3692 exact=1 seed=2712304 pos=20 posarg=2 capb=2 capn=128
  both n=13 data=3692 exact=1 seed=2712305 pos=20 posarg=2 capb=2 capn=32 bool0=96
  # translated analogues, rule P only: the same shapes with the target pads moved to the first selectable pads
  r $SHP seed=2712301 posarg=2 wordcap=2 wordblock=60 wordlq=3 capbase=1280 res=1280
  r $SHP seed=2712302 posarg=0 wordcap=0 wordblock=57 wordlq=6 capbase=1280 res=1280
  r $SHP seed=2712303 posarg=5 wordcap=5 wordblock=42 wordlq=3 capbase=1280 q=1 res=1280
  r n=13 data=3692 exact=1 seed=2712304 pos=20 posarg=2 capb=2 capn=128 capbase=1280 res=1280
  r n=13 data=3692 exact=1 seed=2712305 pos=20 posarg=2 capb=2 capn=32 bool0=96 capbase=1280 res=1280
  r n=13 data=3692 exact=1 seed=2712306 pos=23 posarg=58 posarg2=33 capb=5 capn=128 capbase=1280 res=1280
  # events of Theorem P's class (Hall violators), rule P
  both n=13 data=3692 exact=1 seed=2712307 tj=2 tt=1 tmode=1
  both n=13 data=3692 exact=1 seed=2712308 blkj=7 blkt=8
  both n=13 data=3692 exact=1 seed=2712309 blkj=6 blkt=7
) > $L/forced13.log 2>&1
( both n=16 data=30916 exact=1 seed=2712311 dead=8
  both n=16 data=30916 exact=1 seed=2712312 deadsame=8 q=1
  both n=16 data=62280 exact=1 seed=2712313 dead=40
  both n=16 data=30916 exact=1 seed=2712314 pos=20 posarg=2 capb=2 capn=128
  both n=16 data=30916 exact=1 seed=2712315 pos=20 posarg=2 capb=2 capn=32 bool0=96
  r n=16 data=30916 exact=1 seed=2712314 pos=20 posarg=2 capb=2 capn=128 capbase=1280 res=1280
  r n=16 data=30916 exact=1 seed=2712315 pos=20 posarg=2 capb=2 capn=32 bool0=96 capbase=1280 res=1280
  r n=16 data=30916 exact=1 seed=2712316 tj=2 tt=1 tmode=1 res=1280
  r n=16 data=62280 exact=1 seed=2712317 pos=20 posarg=5 capb=5 capn=128 capbase=1280 res=1280
) > $L/forced16.log 2>&1
( both n=17 data=114581 exact=1 seed=2712321 dead=8
  both n=17 data=69332 exact=1 seed=2712322 deadsame=8 q=1
  both n=17 data=114581 exact=1 seed=2712323 pos=20 posarg=2 capb=2 capn=32 bool0=96
  both n=17 data=69332 exact=1 seed=2712324 pos=20 posarg=4 capb=4 capn=128
  r n=17 data=114581 exact=1 seed=2712323 pos=20 posarg=2 capb=2 capn=32 bool0=96 capbase=1280 res=1280
  r n=17 data=69332 exact=1 seed=2712324 pos=20 posarg=4 capb=4 capn=128 capbase=1280 res=1280
  r n=17 data=114581 exact=1 seed=2712326 tj=2 tt=1 tmode=1 res=1280
) > $L/forced17.log 2>&1
echo done > $L/forced.done
