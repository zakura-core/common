#!/bin/bash
# direct check of (a'): rank of eps on the reduced equation set vs rank of delta on the 128 pad words
run(){ echo "### $*"; OMP_NUM_THREADS=1 ./rs2 "$@" -g0z -nopad -D -S 62 0 0 -S 37 14 0x117 -S 37 13 0x117 -S 37 14 0x17 -S 37 14 0x107 -S 37 12 0xffff -S 37 11 0xffff -S 36 15 0x117 -S 37 14 0x8421 | grep -E "DCHECK| P0| P1"; }
run -seed 41
run -seed 42
run -seed 43
run -seed 30 -p0 0-36 -x1 1
run -seed 23 -p0 0-6 -x1 0
run -seed 26 -p0 8000-8007
run -seed 29 -p0 17-23 -p1 3 -x1 2
run -seed 34 -p1 0-27 -x1 28
run -seed 35 -p0 32-38,40-46 -p1 4,5 -x1 6
run -seed 51 -p0 131035-131071
run -seed 52 -p0 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536
