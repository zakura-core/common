#!/bin/bash
U=/tmp/claude-0/s/819529963963/scratchpad/us/impl
V=stock
cd $U/ws-s
run() { local name=$1; shift; local filter=$1; shift
  ( env "$@" $U/bin/hinoki-beep-$V $filter --nocapture ) > $U/logs/beep_${V}_$name.log 2>&1
  echo "EXIT $?" >> $U/logs/beep_${V}_$name.log
}
run structural us_structural US_PROOFS=4
run regrind us_regrinding_prover US_REGRIND=10
run bitflips_small us_bitflips US_GEOM=ks13,small12 US_ALLBITS_MAX_LOG=0 US_STRIDE=1
run fuzz_ks13 us_fuzz US_GEOM=ks13 US_FUZZ=30000 US_PROOFS=8
run fuzz_small12 us_fuzz US_GEOM=small12 US_FUZZ=10000 US_PROOFS=8
run fuzz_rec16 us_fuzz US_GEOM=rec16 US_FUZZ=10000 US_PROOFS=4
run fuzz_rec17 us_fuzz US_GEOM=rec17 US_FUZZ=5000 US_PROOFS=3
run bitflips_rec16 us_bitflips US_GEOM=rec16 US_STRIDE=4
run bitflips_rec17 us_bitflips US_GEOM=rec17 US_STRIDE=16
for v in "ws-h tgt-h hybrid" "ws-s tgt-s stock"; do set -- $v; cd $U/$1; (US_EXCHANGE=$U/exchange $U/bin/hinoki-beep-$3 us_cross_protocol --nocapture) > $U/logs/beep_$3_cross_read.log 2>&1; done
echo done > $U/logs/master.done
