#!/bin/bash
R=/tmp/claude-0/s/819529963963/scratchpad/rp/impl
while [ ! -f $R/logs/q9.done ]; do sleep 5; done
F="recovery-circuit,zip32-addresses,key-switch-device,test-device-key"
cd $R/ti-p; export CARGO_TARGET_DIR=$R/tgt-ti-p RP_TIME=1
{
echo "### regenerate (lib)"; ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF=1 cargo test -p zakura-orchard --release --features $F --lib -- recovery::key_switch::authorization::tests stored_join_split_proof_verifies 2>&1 | grep '^test \|test result'
echo "### regenerate (key_switch_device)"; ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF=1 cargo test -p zakura-orchard --release --features $F --test key_switch_device 2>&1 | grep '^test \|test result'
echo "### verify (lib, no regeneration)"; cargo test -p zakura-orchard --release --features $F --lib -- recovery::key_switch::authorization::tests stored_join_split_proof_verifies pinned digest 2>&1 | grep '^test \|test result'
echo "### verify (key_switch_device)"; cargo test -p zakura-orchard --release --features $F --test key_switch_device -- --nocapture 2>&1 | grep '^test \|test result\|RPTIME'
echo "### files changed against the repository"; diff -rq /home/user/common/crates/orchard/src $R/ti-p/crates/orchard/src
} > $R/logs/orchard_p_regen.log 2>&1
# device-prover test on the other two builds (time and peak memory of the low-memory prover)
for v in 3072 2048; do cd $R/ti-$v; CARGO_TARGET_DIR=$R/tgt-ti-$v cargo test -p zakura-orchard --release --features recovery-circuit,zip32-addresses,key-switch-device,test-device-key --test key_switch_device -- --nocapture 2>&1 | grep '^test \|test result\|RPTIME\|Running' > $R/logs/orchard_${v}_key_switch_device.log; done
echo done > $R/logs/q10.done
