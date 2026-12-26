#!/bin/bash
# exceptional position sets and small data, generic scalars (spec 0), folds 1..6, 3000 columns
EXC=( "-seed 30 -p0 0-36" "-seed 34 -p1 0-27" "-seed 36 -p0 0-36 -p1 0-27" "-seed 23 -p0 0-6" "-seed 25 -p1 2,3 -p0 17" "-seed 26 -p0 8000-8007" "-seed 35 -p0 32-38,40-46 -p1 4,5" "-seed 24 -p0 0-3" "-seed 27 -p0 8000-8006" "-seed 28 -p1 0 -p0 3" "-seed 29 -p0 17-23 -p1 3" "-seed 33 -A 30720" "-seed 31 -A 3072" "-seed 32 -A 3200" )
for c in "${EXC[@]}"; do echo "### $c -spec 0"; ./tri $c -spec 0 -cols 3000 -folds 0x7e | grep -E "TRI"; done
