#!/bin/bash
# end-to-end: same position pair into (a) my RC13 + cheap line's ranks_U, (b) the harness row model with an honest-law mixer:
# exact check E and pad rank. Claim under test (Theorem RC): RC13 pass => rank(V G) = rank_U(nc) + 13 (and (CV)).
cd /tmp/claude-0/s/819529963963/scratchpad/rc/review
KS="packed_log=13 rates=4,7 query_work=13 second_fold_log=3 slacks=12,11 data_words=3692"
a=$1; b=$2; seed=$3
L=$(hunt/hunt pos0=$a pos1=$b seed=$seed trials=1 print=1 | grep "^PRINT")
m=$(echo "$L" | sed 's/.*mine=\([0-9]*\).*/\1/'); rnc=$(echo "$L" | sed 's/.*rnc=\([0-9]*\).*/\1/'); rT=$(echo "$L" | sed 's/.*rT=\([0-9]*\).*/\1/')
p0=$(echo "$L" | sed 's/.* pos0=\([0-9.]*\).*/\1/'); p1=$(echo "$L" | sed 's/.* pos1=\([0-9.]*\).*/\1/')
E=$(RAYON_NUM_THREADS=1 t3072/release/hinoki-rank-experiment mode=rc-synth $KS seed=$seed trials=1 exact=1 rank=0 dir=0 qr=1 pos0=$p0 pos1=$p1 2>&1 | grep EXACT)
acc=$(echo "$E" | sed 's/.*EXACT accept=\([a-z]*\).*/\1/'); rk=$(echo "$E" | sed 's/.* rank=\([0-9]*\) kernel.*/\1/')
v="ok"; if [ "$m" = "1" ] && { [ "$rk" != "$((rnc+13))" ] || [ "$acc" != "true" ]; }; then v="VIOLATION"; fi
echo "E2E pos0=$a pos1=$b seed=$seed | RC13=$m rank_U(nc)=$rnc rank_U(T)=$rT | harness: E accept=$acc rank(VG)=$rk (rank_U(nc)+13=$((rnc+13))) | $v"
