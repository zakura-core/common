#!/bin/bash
# stream 1: generic scalars (spec 0), folds 1..6;  stream 2: proof specialisations (spec 1, spec 2)
EXC=( "-seed 23 -p0 0-6" "-seed 24 -p0 0-3" "-seed 25 -p1 2,3 -p0 17" "-seed 26 -p0 8000-8007" "-seed 27 -p0 8000-8006" "-seed 28 -p1 0 -p0 3" "-seed 29 -p0 17-23 -p1 3" "-seed 30 -p0 0-36" "-seed 34 -p1 0-27" "-seed 35 -p0 32-38,40-46 -p1 4,5" "-seed 36 -p0 0-36 -p1 0-27" "-seed 33 -A 30720" "-seed 31 -A 3072" "-seed 32 -A 3200" )
if [ "$1" = 1 ]; then
  for s in 42 43 44 45 46 47 48 49 50 51; do echo "### -seed $s -spec 0"; ./tri -seed $s -spec 0 -cols 4000 -folds 0x7e | grep -E "TRI"; done
  for c in "${EXC[@]}"; do echo "### $c -spec 0"; ./tri $c -spec 0 -cols 4000 -folds 0x7e | grep -E "TRI"; done
else
  for s in 41 42 43 44 45; do echo "### -seed $s -spec 1"; ./tri -seed $s -spec 1 -cols 4000 -folds 0x7c | grep -E "TRI"; done
  for c in "${EXC[@]}"; do echo "### $c -spec 1"; ./tri $c -spec 1 -cols 4000 -folds 0x7c | grep -E "TRI"; done
  for s in 41 42; do echo "### -seed $s -spec 2"; ./tri -seed $s -spec 2 -cols 4000 -folds 0x7e | grep -E "TRI"; done
  for c in "${EXC[@]:7:4}"; do echo "### $c -spec 2"; ./tri $c -spec 2 -cols 4000 -folds 0x7e | grep -E "TRI"; done
fi
