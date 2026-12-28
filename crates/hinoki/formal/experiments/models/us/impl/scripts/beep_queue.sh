#!/bin/bash
# usage: beep_queue.sh ws-h tgt-h hybrid
U=/tmp/claude-0/s/819529963963/scratchpad/us/impl
W=$1; T=$2; V=$3
cd $U/$W
run() { # name, env..., filter
  local name=$1; shift
  local filter=$1; shift
  ( env "$@" $U/bin/hinoki-beep-$V $filter --nocapture ) > $U/logs/beep_${V}_$name.log 2>&1
  echo "EXIT $?" >> $U/logs/beep_${V}_$name.log
}
mkdir -p $U/exchange
run commit "us_multiproof us_hash us_bound us_geometry"
run cross_write us_cross_protocol US_EXCHANGE=$U/exchange US_WRITE=1
run statement us_statement_flips
run structural us_structural US_PROOFS=4
run regrind us_regrinding_prover US_REGRIND=10
run bitflips_small us_bitflips US_GEOM=ks13,small12
run fuzz_ks13 us_fuzz US_GEOM=ks13 US_FUZZ=60000 US_PROOFS=8
run fuzz_small12 us_fuzz US_GEOM=small12 US_FUZZ=20000 US_PROOFS=8
run fuzz_rec16 us_fuzz US_GEOM=rec16 US_FUZZ=30000 US_PROOFS=4
run fuzz_rec17 us_fuzz US_GEOM=rec17 US_FUZZ=12000 US_PROOFS=3
run bitflips_rec16 us_bitflips US_GEOM=rec16 US_STRIDE=2
run bitflips_rec17 us_bitflips US_GEOM=rec17 US_STRIDE=8
echo done > $U/logs/beep_${V}.done
