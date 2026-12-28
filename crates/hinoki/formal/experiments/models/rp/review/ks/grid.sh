#!/bin/bash
# reviewer's adversarial grid: higher-probability structured sets than the failing family of rp-ks13
s=7000000
run(){ ./ks13r mode=word seed=$s trials=${3:-3} pos0=$1 pos1=$2 | grep WORD | sed "s/^/[$1|$2] /"; s=$((s+10)); }
for c in 9 10 11 12; do for p1 in rand sub:5:32 sub:6:33 sub:7:33 sub:8:33 sub:9:33 sub:10:33 sub:11:33 sub:12:33 rng:16:16 lo:32 rng:32:32; do run sub:$c:58 $p1; done; done
for p1 in sub:5:32 sub:6:33 sub:7:33 sub:8:33 sub:9:33 sub:10:33 sub:11:33 sub:12:33 lo:32 rng:16:16 rng:32:32 lo:33 top:33; do run rand $p1 4; done
for k in 30 40 46 50 52 54 55 56 57; do for p1 in lo:32 rng:16:16 sub:5:32 sub:5:20 sub:5:24 sub:5:28 sub:6:33 lo:16; do run sub:8:$k $p1; run sub:7:$k $p1; run sub:6:$k $p1; run sub:5:32,sub:8:$((k-32>0?k-32:1)) $p1; done; done
for p0 in aff:8:58 aff:7:58 aff:9:58 aff:10:58 rng:256:256 rng:4096:256 rng:7936:256 mul:5:58 mul:6:58; do for p1 in rng:16:16 lo:32 aff:5:32 aff:6:33 sub:5:32 rng:32:32; do run $p0 $p1; done; done
