#!/bin/bash
# forced configurations for the full model krx (all 32,256 columns of U); compare with ./pos kpos on the same low positions
run(){ echo "== $*"; ./krx "$@" | grep -v "^Q[01]:"; }
run -seed 201 -pos0 5 -fill -probe1 0,1,2,3
run -seed 202 -pos0 0-6 -fill -probe1 0,1
run -seed 203 -pos0 17,25,26 -pos1 3 -fill -probe1 2,0,1
run -seed 204 -pos0 9,10,12,3 -pos1 2 -fill -probe1 0,1,3
run -seed 205 -pos0 4096,4097,8000,8001,12000,12001,16000,16001,5 -fill -probe1 0,1,7,300
run -seed 206 -pos0 33,41 -pos1 4,5,6 -fill -probe1 7,0
run -seed 207 -pos0 5,9,17,25 -pos1 0,1,2,3 -fill -probe1 4,5,16,20
run -seed 208 -pos0 2,3,4,8,9,16,17,18,24 -pos1 3 -fill -probe1 0,1,2,5
