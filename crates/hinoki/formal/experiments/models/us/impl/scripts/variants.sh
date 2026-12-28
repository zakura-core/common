#!/bin/bash
U=/tmp/claude-0/s/819529963963/scratchpad/us/impl
while [ ! -f $U/logs/orchard1.done ]; do sleep 20; done
export CARGO_TARGET_DIR=$U/tgt-c
cd $U/ws-c
cargo test -p zakura-hinoki --release > $U/logs/hinoki_clean_final.log 2>&1; echo "EXIT $?" >> $U/logs/hinoki_clean_final.log
cargo test -p zakura-hinoki --release --features device-key,device-prover,merkle-batches,xof-batches,parallel-projection,unstable-temporary-products > $U/logs/hinoki_clean_final_features.log 2>&1; echo "EXIT $?" >> $U/logs/hinoki_clean_final_features.log
cd $U/ws-h3072
cargo test -p zakura-hinoki --release > $U/logs/hinoki_h3072_first.log 2>&1; echo "EXIT $?" >> $U/logs/hinoki_h3072_first.log
python3 $U/scripts/fixdigests.py $U/logs/hinoki_h3072_first.log $U/ws-h3072/crates/hinoki/src > $U/logs/hinoki_h3072_fixdigests.log 2>&1
US_REGEN=1 HALO2_HINOKI_TEST_GENERATE_NEW_PROOFS=1 cargo test -p zakura-hinoki --release --lib -- us_regenerate layered_products_verify_the_pinned_proof known_answers > $U/logs/hinoki_h3072_regen.log 2>&1
mkdir -p $U/fixtures-hybrid3072; cp crates/hinoki/src/proof/tests/*.proof crates/hinoki/src/proof/tests/*.bin $U/fixtures-hybrid3072/
cargo test -p zakura-hinoki --release > $U/logs/hinoki_h3072_final.log 2>&1; echo "EXIT $?" >> $U/logs/hinoki_h3072_final.log
cargo test -p zakura-hinoki --release --features device-key,device-prover,merkle-batches,xof-batches,parallel-projection,unstable-temporary-products > $U/logs/hinoki_h3072_features.log 2>&1; echo "EXIT $?" >> $U/logs/hinoki_h3072_features.log
echo done > $U/logs/variants.done
