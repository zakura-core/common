#!/bin/bash
# rkx: pad-space and U-space checks of the O-route (t100-lvl0.md). Theorem-F column set for U ranks.
run(){ echo "### rkx $*"; ./rkx "$@" | grep -E "xseed|rows:|PAD|UCOL|CHECK"; }
run -seed 51
run -seed 52 -g0z
run -seed 53 -q0
# zeroed chosen batching scalars (delta_d test): a' >= rank((nc+O+lanes)G) - #zeroed
run -seed 54 -zero 0
run -seed 55 -zero 0,1
run -seed 56 -zero 4,9,11
run -seed 57 -zero 0,1,2,3,4,5,6,7,8,9,10,11,12
# collisions of a challenge slice vector with ev_x0 (E_D(x0)-type events), x0 fixed
run -seed 58 -x0 70001 -coll 1
run -seed 59 -x0 70001 -coll 2
run -seed 60 -x0 70001 -coll 3
run -seed 61 -x0 70001 -coll 4
run -seed 62 -x1 30001 -coll 5
# exceptional positions
run -seed 63 -p0 0-5 -x1 0 -x0 6
run -seed 64 -p0 8-13 -x1 1 -x0 7
run -seed 65 -p0 0-36 -p1 0-27 -x1 28 -x0 37
