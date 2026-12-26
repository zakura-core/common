#!/bin/bash
cd /tmp/claude-0/s/819529963963/scratchpad/hall/matroid; export OMP_NUM_THREADS=4
for i in $(seq 0 15); do s=$((300+i)); b=$(( (i*37+11) % 128 )); echo "smode1 seed=$s boolx=$b $(./rank2d -seed $s -boolx $b -nocheck -smode 1 | grep -o 'rank=[0-9]*')"; done
for k in 0.7 0.5 0.4 0.35; do echo "smode4 keep=$k $(./rank2d -seed 100 -boolx 0 -nocheck -smode 4 -keep $k | grep -o 'rank=[0-9]*')"; done
for k in 0.5 0.3 0.2; do echo "smode5 keep=$k $(./rank2d -seed 100 -boolx 0 -nocheck -smode 5 -keep $k | grep -o 'rank=[0-9]*')"; done
echo "smode1 full check:"; ./rank2d -seed 100 -boolx 0 -smode 1 | grep -v "opened level" | cut -c1-200
