. /tmp/claude-0/s/819529963963/scratchpad/rp/system/scripts/geo.sh
while pgrep -f "scripts/runA.sh" > /dev/null; do sleep 5; done
X(){ b=$1; shift; $R/tgt-$b/release/hinoki-rank-experiment "$@"; }
# C: malicious-verifier family L1 (all seven fold challenges 1), JS2 geometry, same seed in both builds
FORCE="ch:x1,ch:x1@row0,ch:x1@low0,ch:x1@low1,ch:x1@low"
( run stock l1js 28122711 1 "$FORCE" $JS; X stock mode=rp-l1pred circuit=1 seed=28122711 trial=0 >> $L/x6_stock_l1js.log ) &
( run p80 l1js 28122711 1 "$FORCE" $JS; X p80 mode=rp-l1pred circuit=1 seed=28122711 trial=0 >> $L/x6_p80_l1js.log ) &
( run p80 l1ks 28122712 1 "$FORCE" $KS; X p80 mode=rp-l1pred circuit=0 seed=28122712 trial=0 q0=58 q1=33 >> $L/x6_p80_l1ks.log
  run stock l1ks 28122712 1 "$FORCE" $KS; X stock mode=rp-l1pred circuit=0 seed=28122712 trial=0 q0=58 q1=33 >> $L/x6_stock_l1ks.log ) &
# D: PAD_WORDS = 2048 with reserve 1280 (768 selectable pads): honest transcripts where Policy::new accepts
( run p80-2048 ks 28122721 1 "" $KS; run p80-2048 js2 28122722 1 "" $JS; run p80-2048 pay 28122723 1 "" $PAY ) &
wait
( run p80-2048 k69 28122724 1 "" $K69 ) &
( run p80-2048 sap 28122725 1 "" $SAP ) &
# B: margins (synthetic extra opened rows until the clear-view condition first fails), rule P_80 and stock
mar(){ b=$1; tag=$2; seed=$3; fams=$4; shift 4; $R/tgt-$b/release/hinoki-rank-experiment mode=x6-run "$@" seed=$seed trials=1 q=zero margin=$fams margin_trials=1 margin_cap=420 full_rank_trials=0 margin_exact=1 > $L/margin_${b}_$tag.log 2>&1; echo "EXIT $?" >> $L/margin_${b}_$tag.log; }
( mar p80 js2 28122731 l0rand,l0low,mix $JS ) &
( mar p80 ks 28122732 l0rand,l0low $KS; mar p80 pay 28122734 l0rand $PAY ) &
wait
( mar p80 ksv 28122733 l0rand $KSV ) &
( mar stock ksv 28122733 l0rand $KSV ) &
( mar stock js2 28122731 l0rand $JS; run p80 js2b 28122741 2 "low,alias1,coset,block" $JS ) &
wait
