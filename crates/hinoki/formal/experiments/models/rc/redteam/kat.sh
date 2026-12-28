#!/bin/bash
# negative / boundary known-answer instances for any implementation of Good: forced public data (pad selection obeying both mixer rules, positions, challenges)
cd /tmp/claude-0/s/819529963963/scratchpad/rc/redteam
k(){ tag=$1; bin=$2; shift 2; echo "## $tag : $bin $*"; ./$bin "$@" exact=1 2>/dev/null | grep "forced:\|^EXACT" | cut -c1-520; }
for b in rf3072 rf2048; do
k SH2_13            $b n=13 data=3692 seed=77 pos=30 posarg=2 posarg2=32 wordcap=2 wordblock=60 wordlq=3
k SH2_13_control    $b n=13 data=3692 seed=77 pos=30 posarg=2 posarg2=32 wordcap=2 wordblock=60 wordlq=3 wordn=15
k CAP2_16           $b n=16 data=30916 seed=1 pos=20 posarg=2 capb=2 capn=128
k CAP2_16_127lanes  $b n=16 data=30916 seed=1 pos=20 posarg=2 capb=2 capn=127
k TB_13_7on8        $b n=13 data=3692 seed=5 blkj=7 blkt=8
k TB_13_6on7        $b n=13 data=3692 seed=5 blkj=6 blkt=7
k L1_allbool_pos0   $b n=16 data=30916 seed=9 bool1=127 pos=20 posarg=0
k L4_nongeneral_13  $b n=13 data=3692 seed=11 pos=21
k L4b_nongeneral_13 $b n=13 data=3692 seed=12 pos=22
k lowpos_13         $b n=13 data=3692 seed=13 pos=2
k honest_13         $b n=13 data=3692 seed=14
done > logs/kat.log 2>&1
