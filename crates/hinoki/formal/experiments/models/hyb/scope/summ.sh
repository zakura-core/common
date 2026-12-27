#!/bin/bash
# summ.sh: one block per batch from the harness logs (*.rust.log) and the model logs (*.mx.log)
cd /tmp/claude-0/s/819529963963/scratchpad/hyb/scope/logs
for r in *.rust.log; do t=${r%.rust.log}; m=$t.mx.log
 echo "=== $t   $(head -1 $r | cut -c1-160)"
 echo "  harness (real prover, all rows): transcripts $(grep -c '^trial' $r); pad-rank $(grep '^trial' $r | sed 's/.*pad-rank=\([0-9]*\).*/\1/' | sort | uniq -c | tr -s ' ' | tr '\n' ',')"
 echo "    L0 d histogram / S / B: $(grep '^   L0:' $r | sed 's/.*unopened=\([0-9]*\) rank-hist=\(\[[^]]*\]\) S=\([0-9]*\) B=\([0-9]*\).*/unopened \1 \2 S=\3 B=\4/' | sort | uniq -c | tr -s ' ' | tr '\n' ';')"
 echo "    L1 d histogram / S / B: $(grep '^   L1:' $r | sed 's/.*unopened=\([0-9]*\) rank-hist=\(\[[^]]*\]\) S=\([0-9]*\) B=\([0-9]*\).*/unopened \1 \2 S=\3 B=\4/' | sort | uniq -c | tr -s ' ' | tr '\n' ';')"
 [ -f $m ] || continue
 echo "  model mx.c: dumps compared $(grep -c '^RESULT' $m), RESULT AGREE $(grep -c '^RESULT AGREE' $m); view-matrix lines with mismatches 0: $(grep -c 'VIEW MATRIX.*mismatches 0 ' $m); d lines with mismatches 0: $(grep -c 'PROBE d_x model vs harness.*mismatches 0' $m)"
 echo "    ranks: $(grep '^ RANKS' $m | sed 's/.*rank(nc G)=\([0-9]*\) *coef mod nc=\([0-9]*\) *a=rank(VG)=\([0-9]*\).*\(EQUAL\|DIFFER\).*/rank(ncG)=\1 coef-mod-nc=\2 a=\3 \4/' | sort | uniq -c | tr -s ' ' | tr '\n' ';')"
 echo "    probe d (model): $(grep '^ PROBE d_x level' $m | sed 's/(\([0-9]*\) rows): model histogram/:/' | sort | uniq -c | tr -s ' ' | tr '\n' ';')"
 echo "    L0+ (A)/E_D: $(grep '^ L0+ (A)' $m | sed 's/.*= \([0-9]*\) ; not E_D.*for \([0-9]*\) of \([0-9]*\) probe.*/rank \1, not-E_D \2 of \3/' | sort | uniq -c | tr -s ' ' | tr '\n' ';')"
 echo "    L0+ PAD: $(grep '^ L0+ PAD: ' $m | sed 's/rank(nc G)=[0-9]* *//' | sort | uniq -c | tr -s ' ' | tr '\n' ';')"
 echo "    L0+ PAD x: $(grep '^ L0+ PAD x' $m | sed 's/.*lanes mod that=\([0-9]*\).*that=\(-*[0-9]*\)$/lanes mod (nc+O)G = \1, a_x - rank((nc+O+lanes)G) = \2/' | sort | uniq -c | tr -s ' ' | tr '\n' ';')"
 echo "    L0+ U: $(grep '^ L0+ U: rank_U' $m | sed 's/rank_U(nc)>=[0-9]* *//; s/a=[0-9]* <= rank_U(nc)+13: //' | sort | uniq -c | tr -s ' ' | tr '\n' ';')"
 echo "    L0+ U x: $(grep '^ L0+ U x' $m | sed 's/x=[0-9]*/x/' | sort | uniq -c | tr -s ' ' | tr '\n' ';')"
 echo "    L0+ U coef mod nc (actual gamma_0): $(grep '^ L0+ U: coef mod nc' $m | sort | uniq -c | tr -s ' ' | tr '\n' ';')"
 echo "    gamma_0=0 runs: $(grep '^ \[g0z\]' $m | grep 'coef mod nc =\|O mod nc' | sed 's/rank_U(nc)>=[0-9]* *//; s/rank(nc G)=[0-9]* *//; s/a=[0-9]* <= rank_U(nc)+13: //; s/a - rank(nc G)=[0-9]*//' | sort | uniq -c | tr -s ' ' | tr '\n' ';')"
done
