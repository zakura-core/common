#!/bin/bash
# post.sh <tag> <nL> : C model on every dump of dump/<tag> (entry-by-entry comparison), L0+ objects on the first <nL> honest
# dumps and on every forced dump, matching statistics on every honest dump; then delete the dumps.
R=/tmp/claude-0/s/819529963963/scratchpad/r3k/run
tag=$1; nL=$2; d=$R/dump/$tag
export OMP_WAIT_POLICY=passive OMP_NUM_THREADS=1
one() { f=$1; i=$2; b=$(basename $f .bin); o=$d/$b.mxlog
  { echo "### $b"; $R/mx $f 2>&1
    if [[ $b == *honest* && $i -lt $nL ]] || [[ $b == *_low || $b == *_alias1 || $b == *_coset ]]; then $R/mx $f -L -nx 2 2>&1 | grep "L0+" | sed 's/^/ [L]/'; fi
    if [[ $b == *honest* && $i -lt $nL ]]; then $R/mx $f -L -g0z -nx 0 2>&1 | grep -E "coef mod nc =|O mod nc" | sed 's/^/ [g0z]/'; fi
    if [[ $b == *honest* ]]; then python3 $R/matchdef.py $f 20; fi; } > $o 2>&1
  rm -f $f; }
hone() { f=$1; b=$(basename $f .hdr); { echo "### $b"; $R/mx $f 2>&1 | grep -v "^ PROBE\|^ VIEW MATRIX"; python3 $R/matchdef.py $f 20; } > $d/$b.mxlog 2>&1; rm -f $f; }
for f in $(ls $d/*.hdr 2>/dev/null | sort -V); do hone $f & while [ $(jobs -r | wc -l) -ge 3 ]; do sleep 1; done; done; wait
i=0; for f in $(ls $d/*honest.bin | sort -V) $(ls $d/*.bin | grep -v honest | sort -V); do one $f $i & i=$((i+1)); while [ $(jobs -r | wc -l) -ge 3 ]; do sleep 1; done; done; wait
cat $(ls $d/*.mxlog | sort -V) > $R/logs/$tag.mx.log; rm -f $d/*.mxlog; echo DONE >> $R/logs/$tag.mx.log
