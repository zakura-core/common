#!/bin/bash
# end-to-end: rank of T_0 + lanes(x1) on the minimal Theorem-F' set (reserve 662 pads, K1 = pad blocks + first 92 mixed blocks,
# one coordinate per K1 word, one per other block) against the old Theorem-F set (prefix 62) with the same K1.
run(){ echo "### $*"; OMP_NUM_THREADS=1 ./rs2 "$@" -g0z -nopad -smin 92 -S 37 14 0x117 -S 62 0 0 | grep -E "SCHECK|D1:"; }
run -seed 42
run -seed 43
run -seed 30 -p0 0-36 -x1 1
run -seed 23 -p0 0-6 -x1 0
run -seed 24 -p0 0-3 -x1 0
run -seed 29 -p0 17-23 -p1 3 -x1 2
run -seed 26 -p0 8000-8007
run -seed 35 -p0 32-38,40-46 -p1 4,5 -x1 6
run -seed 34 -p1 0-27 -x1 28
