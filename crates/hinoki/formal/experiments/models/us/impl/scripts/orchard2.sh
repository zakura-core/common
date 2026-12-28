#!/bin/bash
U=/tmp/claude-0/s/819529963963/scratchpad/us/impl
while [ ! -f $U/logs/variants.done ]; do sleep 20; done
cd $U/ws-h
export CARGO_TARGET_DIR=$U/tgt-ho
F=recovery-circuit,zip32-addresses,key-switch-device,test-device-key
L=$U/logs/orchard_h_regen.log
(ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF=1 cargo test -p zakura-orchard --release --features $F --lib -- key_matches_the_pinned_digest keys_match_the_pinned_digests stored_join_split_proof_verifies verifies_a_device_proof device_key_matches_the_statement --nocapture) > $L 2>&1; echo "EXIT $?" >> $L
(ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF=1 cargo test -p zakura-orchard --release --features $F --test key_switch_device -- --nocapture) >> $L 2>&1; echo "EXIT $?" >> $L
# second pass: the proofs are made again now that the digests compiled in are the new ones
(ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF=1 cargo test -p zakura-orchard --release --features $F --lib -- key_matches_the_pinned_digest keys_match_the_pinned_digests stored_join_split_proof_verifies verifies_a_device_proof device_key_matches_the_statement --nocapture) >> $L 2>&1; echo "EXIT $?" >> $L
(ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF=1 cargo test -p zakura-orchard --release --features $F --test key_switch_device -- --nocapture) >> $L 2>&1; echo "EXIT $?" >> $L
mkdir -p $U/fixtures-hybrid-orchard; (cd /home/user/common/crates/orchard/src/circuit_data && for f in *; do cmp -s $f $U/ws-h/crates/orchard/src/circuit_data/$f || cp $U/ws-h/crates/orchard/src/circuit_data/$f $U/fixtures-hybrid-orchard/; done)
cargo test -p zakura-orchard --release --features recovery-circuit,zip32-addresses --lib recovery -- --skip us_attack > $U/logs/orchard_h2_lib_recovery.log 2>&1; echo "EXIT $?" >> $U/logs/orchard_h2_lib_recovery.log
cargo test -p zakura-orchard --release --features recovery-circuit,zip32-addresses --test join_split > $U/logs/orchard_h2_join_split.log 2>&1; echo "EXIT $?" >> $U/logs/orchard_h2_join_split.log
cargo test -p zakura-orchard --release --features $F --test key_switch_device > $U/logs/orchard_h2_key_switch_device.log 2>&1; echo "EXIT $?" >> $U/logs/orchard_h2_key_switch_device.log
cargo test -p zakura-orchard --release --features $F --lib -- recovery::key_switch::authorization::tests device_key --skip us_attack > $U/logs/orchard_h2_device_features.log 2>&1; echo "EXIT $?" >> $U/logs/orchard_h2_device_features.log
(US_ORCHARD_FUZZ=6000 US_OTHER_FIXTURES=$U/fixtures-stock-orchard cargo test -p zakura-orchard --release --features recovery-circuit,zip32-addresses --lib -- us_attack --nocapture) > $U/logs/orchard_h_attack.log 2>&1; echo "EXIT $?" >> $U/logs/orchard_h_attack.log
cd $U/ws-s
export CARGO_TARGET_DIR=$U/tgt-so
(US_ORCHARD_FUZZ=6000 US_OTHER_FIXTURES=$U/fixtures-hybrid-orchard cargo test -p zakura-orchard --release --features recovery-circuit,zip32-addresses --lib -- us_attack --nocapture) > $U/logs/orchard_s_attack.log 2>&1; echo "EXIT $?" >> $U/logs/orchard_s_attack.log
echo done > $U/logs/orchard2.done
