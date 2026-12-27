#!/bin/bash
run(){ echo "### rkx2 $*"; ./rkx2 "$@" | grep -E "xseed|PAD|UCOL|CHECK"; }
# delta_d stress: no ext source (q = 0 or gamma0 = 0), chosen batching scalars set to 0
run -seed 71 -q0 -zero 0
run -seed 72 -q0 -zero 0,1
run -seed 73 -g0z -zero 2,3,4,5
run -seed 74 -q0 -zero 8,9,10,11,12
run -seed 75 -q0 -zero 0,1,2,3,4,5,6,7,8,9,10,11,12
run -seed 76 -q0 -zero 0,1 -x0 70001 -coll 3
run -seed 77 -p0 0-6 -x1 0 -x0 7 -q0 -zero 10,11
