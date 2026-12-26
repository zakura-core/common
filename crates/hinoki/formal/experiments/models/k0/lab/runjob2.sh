#!/bin/bash
# usage: runjob2.sh <exp> <tag> <k0lab_b args...>   (k0lab_b = k0lab + -bruteU option + CLAIMREL check)
cd /tmp/claude-0/s/819529963963/scratchpad/k0/lab
exp=$1; tag=$2; shift 2
mkdir -p logs/$exp
[ -s logs/$exp/$tag.log ] && grep -q '^RES' logs/$exp/$tag.log && exit 0
./k0lab_b "$@" > logs/$exp/$tag.log 2> logs/$exp/$tag.err
[ -s logs/$exp/$tag.err ] || rm -f logs/$exp/$tag.err
