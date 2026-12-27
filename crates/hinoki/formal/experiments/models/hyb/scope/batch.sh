#!/bin/bash
# batch.sh <tag> <binary> <mx flags> <harness args...>: real-prover dump, then the C model on every dump, then delete the dumps
S=/tmp/claude-0/s/819529963963/scratchpad/hyb/scope
tag=$1; bin=$2; mxf=$3; shift 3
d=$S/dump/$tag; mkdir -p $d
echo "\$ $(basename $(dirname $(dirname $bin))) mode=x4-dump $*" > $S/logs/$tag.rust.log
$bin mode=x4-dump out=$d "$@" >> $S/logs/$tag.rust.log 2>&1
: > $S/logs/$tag.mx.log
n=0; for f in $d/*.bin; do $S/mx $f $mxf >> $S/logs/$tag.mx.log 2>&1; if [ -n "$K0" ] && [ $n -lt $K0 ]; then $S/mx $f -L -g0z 2>&1 | grep -E "gamma_0|coef mod nc =|O mod nc" | sed "s/^/ [g0z]/" >> $S/logs/$tag.mx.log; fi; n=$((n+1)); rm -f $f; done
echo DONE >> $S/logs/$tag.mx.log
