#!/bin/bash
cd /tmp/claude-0/s/819529963963/scratchpad/l1/review
run(){ ./krv "$@" 2>&1; echo; }
run -seed 11 -x 0,300 -kmix 1
run -seed 12 -pos0 0-36 -x 0,1,2,3,4
run -seed 13 -pos0 0-4 -x 0 -lane 1
run -seed 14 -pos0 16-19,24-27 -x 2,3 -lane 2
run -seed 15 -pos0 17,25 -pos1 2 -x 3 -kmix 1
run -seed 16 -pos0 32-38,40-45 -pos1 4,5 -x 6,7
run -seed 17 -pos1 16-31 -x 0,1,2,3
run -seed 18 -pos1 0-27 -x 28,29
run -seed 19 -pos0 131035-131071 -pos1 65508-65535 -x 0,65000 -kmix 1
run -seed 20 -pos0 0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256,264,272,280,288 -pos1 4,5,6 -x 7,0,1,2,3,16
run -seed 21 -pos0 0-5 -x 0 -kmix 1 -lane 1
run -seed 22 -pos0 8,9 -pos1 0 -x 1
run -seed 23 -pos0 64-70,72-74 -pos1 8-14 -x 15
