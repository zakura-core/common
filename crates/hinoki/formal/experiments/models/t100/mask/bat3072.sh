#!/bin/bash
# 3,072-pad layout, N = 2^15, data 29,696 (no zero region, no filler): 65 random transcripts, two runs each (rkb.c)
# run 1: gamma_0 = 0 (T_0): pad rank, U ranks, (K_x), Theorem F / F' column sets.  run 2: random gamma_0: pad rank and (pads|data) rank, classes.
cd /tmp/claude-0/s/819529963963/scratchpad/t100/mask
export OMP_NUM_THREADS=3 OMP_WAIT_POLICY=passive
for s in $(seq 101 165); do
  ./rkb3072 -seed $s -A 29696 -g0z -U -sigma -nx0 4 -x1 0,1,2,3 -nx1 10
  ./rkb3072 -seed $s -A 29696 -msg -nx0 4 -x1 0,1,2,3 -nx1 10
done
