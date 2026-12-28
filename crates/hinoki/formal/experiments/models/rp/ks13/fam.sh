#!/bin/bash
# structured position families, word-level certificate (mode=word), 2 seeds per pair of families
P0="rand lo:58 lo:32 lo:8 lo:16 rng:8:8 rng:16:16 rng:32:32 rng:64:58 sub:6:58 sub:7:58 sub:8:58 sub:10:58 mul:3:58 mul:4:58 mul:5:58 mul:7:58 top:58 aff:6:58 aff:7:58 rng:4096:58 rng:800:56"
P1="rand lo:33 lo:1 rng:1:1 rng:2:2 rng:4:4 rng:8:8 rng:16:16 rng:32:32 lo:32 sub:6:33 sub:7:33 sub:9:33 mul:1:33 mul:3:33 mul:6:33 mul:8:33 top:33 aff:6:33 rng:64:33 rng:4096:33"
s=${1:-500}
for a in $P0; do for b in $P1; do ./ks13w mode=word seed=$s trials=2 pos0=$a pos1=$b | grep WORD; s=$((s+2)); done; done
