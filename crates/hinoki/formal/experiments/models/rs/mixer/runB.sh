#!/bin/bash
# forced experiments: dead words / collapsed blocks / all mixed coordinates confined to few pads; generic positions
cd /tmp/claude-0/s/819529963963/scratchpad/rs/mixer
L=logs/forced.log
( ./mx2 logn=13 seed=21 dset=1280 ndead=20 ;
  ./mx2 logn=13 seed=22 dset=1280 deadblock=40 ;
  ./mx2 logn=13 seed=23 dset=1280 collapse=8 ;
  ./mx2 logn=13 seed=24 dset=1280 maxpad=1280 ;
  ./mx2 logn=13 seed=25 dset=512 maxpad=512 ;
  ./mx2 logn=13 seed=26 dset=512 maxpad=512 pos0=1 pos1=2 ;
  ./mx2 logn=13 seed=27 dset=1280 priv=1280 collapse=8 ;
  ./mx2 logn=13 seed=28 dset=1280 priv=1280 pos0=1 pos1=1 ;
  ./mx2 logn=13 seed=29 dset=256 maxpad=256 ;
  ./mx2 logn=16 data=62280 seed=31 ;
  ./mx2 logn=16 data=62280 seed=32 maxpad=1024 ;
  ./mx2 logn=16 data=62280 seed=33 collapse=64 ;
  ./mx2 logn=16 data=62280 seed=34 priv=1024 ;
  ./mx2 logn=16 data=30916 seed=35 maxpad=1024 ;
  ./mx2 logn=16 data=30916 seed=36 maxpad=512 ;
  ./mx2 logn=17 data=114581 seed=41 ;
  ./mx2 logn=17 data=114581 seed=42 maxpad=1024 ;
  ./mx2 logn=17 data=114581 seed=43 priv=1024 ) > $L 2>&1
echo done >> $L
