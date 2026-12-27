#!/bin/bash
# run.sh <tag> <pads: 2048|3072> <nL> <harness args...>
R=/tmp/claude-0/s/819529963963/scratchpad/r3k/run
tag=$1; pads=$2; nL=$3; shift 3
bin=$R/tgt-h$pads/release/hinoki-rank-experiment
mkdir -p $R/dump/$tag
echo "\$ tgt-h$pads mode=x5-run $*" > $R/logs/$tag.rust.log
$bin mode=x5-run out=$R/dump/$tag "$@" >> $R/logs/$tag.rust.log 2>&1
echo "EXIT $?" >> $R/logs/$tag.rust.log
$R/post.sh $tag $nL
