#!/bin/bash
# batch2.sh <tag> <binary> <harness args...>: real-prover run (d_x of ALL rows by the harness); the C model on the first dump only
S=/tmp/claude-0/s/819529963963/scratchpad/hyb/scope
tag=$1; bin=$2; shift 2
d=$S/dump/$tag; mkdir -p $d
echo "\$ $(basename $(dirname $(dirname $bin))) mode=x4-dump $*" > $S/logs/$tag.rust.log
$bin mode=x4-dump out=$d "$@" >> $S/logs/$tag.rust.log 2>&1
f=$(ls $d/*.bin | head -1); $S/mx $f -L > $S/logs/$tag.mx.log 2>&1; rm -f $d/*.bin
echo DONE >> $S/logs/$tag.mx.log
