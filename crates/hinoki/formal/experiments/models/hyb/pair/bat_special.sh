#!/bin/bash
# special configurations for the pair model
run(){ echo "### rkp $*"; ./rkp "$@" | grep -E "xseed|PAD:|U \(|ROW|PAIR|HIST|SUMMARY"; }
export OMP_NUM_THREADS=2
run -seed 201 -p0 0-36 -p1 0-27 -x0 37
run -seed 202 -p0 0-5 -x0 6
run -seed 203 -p0 8-13 -x0 7
run -seed 204 -x0 70001 -coll 1 -xs 70000-70015,5,99999
run -seed 205 -x0 70001 -coll 2 -xs 70000-70015,5,99999
run -seed 206 -x0 70001 -coll 3 -xs 70000-70015,5,99999
run -seed 207 -x0 70001 -coll 4 -xs 70000-70015,5,99999
run -seed 208 -q0
run -seed 209 -g0z
run -seed 210 -xs 1000-1127
run -seed 211 -p0 800-806,1024-1038 -xs 807,808-815,1039,1040-1055,0-31
run -seed 212 -p0 0-14,16-30,64-70 -xs 15,31,71,32-63,72-79
run -seed 213 -xs 0-127
run -seed 214 -q0 -g0z -xs 65536-65663
run -seed 215 -zero 0,1,2,3,4,5,6,7,8,9,10,11,12 -q0
