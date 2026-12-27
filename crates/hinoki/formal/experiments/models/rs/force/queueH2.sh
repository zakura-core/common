#!/bin/bash
cd /tmp/claude-0/s/819529963963/scratchpad/rs/force
h(){ ./force n=$1 data=$2 seed=$3 count=$4 > logs/honest$1_$2_$3.log 2> logs/honest$1_$2_$3.err; }
h 17 114581 2600000 67; h 17 69332 2200000 67; h 17 100656 2500000 66
h 16 30916 2000000 250; h 16 62280 2100000 250; h 16 34525 2300000 250; h 16 51931 2400000 250
echo ALLDONE > logs/queueH.done
