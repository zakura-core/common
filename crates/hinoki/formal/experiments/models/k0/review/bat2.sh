#!/bin/bash
# tri-route checks; -cols 4000 = random column subset: rigorous LOWER bounds for ranks on W_f
C="-tri -nofull -cols 4000"
./kr -seed 31 $C
./kr -seed 32 $C -mode hdronly
./kr -seed 33 $C -mode hdr1deep
for P in "-pos0 0-36 -pos1 0-27" "-pos0 8000-8007,20000-20028 -pos1 1000-1027" "-pos0 0-6,16-45 -pos1 0-3,100-123"; do
 ./kr -seed 34 $C $P
 ./kr -seed 35 $C -mode hdronly $P
 ./kr -seed 36 $C -mode hdr1deep $P
done
for u in 1 2 3 4; do
 ./kr -seed 37 $C -mode hdronly -unitrows $u
 ./kr -seed 38 $C -mode hdr1deep -unitrows $u
done
./kr -seed 39 $C -mode hdronly -unitrows 2 -q0 145
./kr -seed 40 $C -mode hdr1deep -unitrows 2 -q0 145
./kr -seed 41 $C -mode hdronly -q1 136
./kr -seed 42 $C -mode hdr1deep -q1 136
./kr -seed 43 $C -mode hdronly -q1 216
./kr -seed 44 $C -mode hdronly -unitrows 2 -q0 1937 -q1 0
