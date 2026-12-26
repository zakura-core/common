#!/bin/bash
# usage: runjob.sh <exp> <tag> <args...>   -> logs/<exp>/<tag>.log
cd /tmp/claude-0/s/819529963963/scratchpad/l1/lab
exp=$1; tag=$2; shift 2
[ -s logs/$exp/$tag.log ] && grep -q '^SUMMARY' logs/$exp/$tag.log && exit 0
./l1lab -tag $tag "$@" > logs/$exp/$tag.log 2>&1
