#!/bin/bash
# targeted grid around the known failing families + mutations + uniform; 4 workers
cd /tmp/claude-0/s/819529963963/scratchpad/rc/review/hunt
P0=""
for c in 50 52 53 54 55 56 57 58; do P0="$P0 sub:6:$c"; done
for c in 52 54 55 56 57 58; do P0="$P0 sub:7:$c"; done
for c in 54 55 56 57 58; do P0="$P0 sub:8:$c"; done
for c in 56 58; do P0="$P0 sub:9:$c mul:1:$c mul:2:$c mul:3:$c"; done
P0="$P0 lo:58 lo:56 lo:48 rng:64:58 rng:8:56 rng:128:58 aff:6:58 aff:7:58 aff:8:58 top:58 sub:5:32 sub:4:16 rand"
P1="rand"
for c in 12 14 15 16; do P1="$P1 rng:16:$c sub:5:$c mul:1:$c sub:4:$c"; done
for c in 26 29 31 32 33; do P1="$P1 rng:32:$c mul:1:$c"; done
P1="$P1 aff:6:33 aff:5:32 sub:6:33 sub:7:33 lo:33 lo:8 rng:8:8 rng:64:33 mul:2:16 mul:3:16 top:33"
s=${1:-1000000}; T=${2:-10}
for a in $P0; do for b in $P1; do echo "pos0=$a pos1=$b seed=$s trials=$T"; s=$((s+T)); done; done > jobs_grid.txt
# mutations of the strongest failing families
for a in sub:7:58 sub:6:58 sub:8:58 mul:2:58; do for b in rng:16:16 mul:1:16 sub:5:16 aff:6:33 mul:1:33 rng:32:29; do for m in "1 0" "2 0" "3 0" "4 0" "0 1" "0 2" "0 4" "2 2" "6 0" "0 8"; do set -- $m; echo "pos0=$a pos1=$b seed=$s trials=6 mut0=$1 mut1=$2"; s=$((s+6)); done; done; done > jobs_mut.txt
# uniform, boolean challenge, degenerate points
for i in $(seq 0 39); do echo "pos0=rand pos1=rand seed=$((3000000+i*100)) trials=100"; done > jobs_uni.txt
for g in 0 1 2 3 4 5 6; do echo "pos0=rand pos1=rand seed=$((3100000+g*100)) trials=20 boolx=$g"; done >> jobs_uni.txt
echo "pos0=rand pos1=rand seed=3200000 trials=100 samept=1" >> jobs_uni.txt
echo "pos0=rand pos1=rand seed=3201000 trials=100 samept=2" >> jobs_uni.txt
cat jobs_grid.txt jobs_mut.txt jobs_uni.txt | xargs -P 4 -I{} bash -c './hunt {}' > ../logs/hunt.log 2>&1
echo DONE >> ../logs/hunt.log
