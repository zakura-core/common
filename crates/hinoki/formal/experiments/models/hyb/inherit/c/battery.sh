#!/bin/bash
W=/tmp/claude-0/s/819529963963/scratchpad/hyb/inherit
run() { echo "### $*"; ./model "$@" 2>&1 | grep -v "^VALIDATE\|^mixer\|^ext_s"; }
{
run $W/dump2.bin -ranks -x 70001 -x 1 -x 99999
run $W/dump3.bin -ranks -x 70001 -x 12345
run $W/dump1.bin -ranks -synth 11 -x 70001 -x 3
run $W/dump1.bin -ranks -synth 12 -coll 1 -x 70001 -x 3
run $W/dump1.bin -ranks -synth 13 -coll 2 -x 70001 -x 3
run $W/dump1.bin -ranks -synth 14 -coll 3 -x 70001 -x 3
run $W/dump1.bin -ranks -synth 15 -coll 4 -x 70001
run $W/dump1.bin -ranks -synth 16 -coll 5 -x 70001
run $W/dump2.bin -ranks -synth 17 -cluster 1 -x 37 -x 38 -x 44 -x 70001
run $W/dump2.bin -ranks -synth 18 -cluster 2 -x 1 -x 9 -x 300 -x 70001
run $W/dump2.bin -ranks -synth 19 -cluster 3 -x 131034 -x 0 -x 70001
run $W/dump3.bin -ranks -synth 20 -qzero -x 70001
run $W/dump3.bin -ranks -synth 21 -g0zero -x 70001
run $W/dump3.bin -ranks -synth 22 -qzero -zerod 15 -x 70001
run $W/dump3.bin -ranks -synth 23 -zerod 15 -x 70001
run $W/dump3.bin -ranks -synth 24 -qzero -zerod 1 -x 70001
run $W/dump1.bin -ranks -synth 25 -dead 8 -x 70001 -x 3
run $W/dump1.bin -ranks -synth 26 -dead 20 -coll 1 -x 70001
run $W/dump2.bin -ranks -synth 27 -cluster 1 -coll 5 -x 37 -dead 4
} > $W/battery.log 2>&1
