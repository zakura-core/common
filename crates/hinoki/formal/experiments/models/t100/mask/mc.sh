#!/bin/bash
cd /tmp/claude-0/s/819529963963/scratchpad/t100/mask
./mcm2048 -trials 400000 -seed 7 > mc2048.log
./mcm2560 -trials 1000000 -seed 8 > mc2560.log
./mcm3072 -trials 3000000 -seed 9 > mc3072.log
./mcm4096 -trials 1000000 -seed 10 > mc4096.log
./mcm2560 -trials 40000 -seed 11 -match > mc2560_match.log
./mcm3072 -trials 40000 -seed 12 -match > mc3072_match.log
./mcm4096 -trials 20000 -seed 13 -match > mc4096_match.log
