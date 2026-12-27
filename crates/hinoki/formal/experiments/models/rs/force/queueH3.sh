#!/bin/bash
cd /tmp/claude-0/s/819529963963/scratchpad/rs/force
h(){ ./forceH n=$1 data=$2 seed=$3 count=$4 panel=16 > logs/honest$1_$2_$3.log 2> logs/honest$1_$2_$3.err; }
( h 13 3692 1000000 5000 ) &
( h 13 3692 2000000 5000 ) &
( h 17 114581 2600000 67; h 17 69332 2200000 67; h 17 100656 2500000 66; h 16 30916 2000000 250; h 16 62280 2100000 250; h 16 34525 2300000 250; h 16 51931 2400000 250 ) &
wait; echo ALLDONE > logs/queueH.done
