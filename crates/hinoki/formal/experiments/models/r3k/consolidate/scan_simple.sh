#!/bin/bash
# Simple form of the tier-1 theorem (reserve 1,024 pads, cap kappa = del - P/128, threshold 11)
# evaluated at pad counts below 3,072 with the reviewer's match.py. Formula evaluation only.
# args: N-tag del list of "NMB"
run() { # P NMB del
  P=$1; NMB=$2; DEL=$3; K=$((DEL - P/128)); NP=$((P/16 - 64)); SP=$((P - 1024))
  LEFT=$((NP + 8*K + NMB - K))
  if [ $LEFT -gt $SP ]; then echo "$P 1024 $NMB $K INFEASIBLE left=$LEFT spendable=$SP"; else python3 match.py $P 1024 $NMB $K 11 | sed "s/$/ left=$LEFT spendable=$SP/"; fi
}
export -f run
for P in 2048 2176 2304 2432 2560 2688 2816 2944; do
  for NMB in 242 270 406 487; do echo "$P $NMB 108"; done
  for NMB in 542 787 896; do echo "$P $NMB 110"; done
done | xargs -P 4 -L 1 bash -c 'run $0 $1 $2' > scan_simple.log 2>&1
