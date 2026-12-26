#!/bin/bash
cd /tmp/claude-0/s/819529963963/scratchpad/l1/audit
run(){ ./krv "$@" 2>&1; echo; }
# audit configurations, not used in any earlier log
run -seed 77001 -pos0 32-35,40-41 -pos1 5,6,7 -x 4,8,70 -kmix 1
run -seed 77002 -pos0 16-18,24-25 -pos1 3 -x 2,0,1
run -seed 77003 -x 0,1,2,12345
run -seed 77004 -pos0 64-66,80-81,100 -pos1 8,9,10,11,12,13,15 -x 14,16 -lane 1
