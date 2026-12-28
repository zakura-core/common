#!/bin/bash
R=/tmp/claude-0/s/819529963963/scratchpad/rp/impl
while [ ! -f $R/logs/q2.done ]; do sleep 5; done
cd $R/ti-p
export RP_TIME=1 CARGO_TARGET_DIR=$R/tgt-ti-p
cargo test -p zakura-orchard --release --features recovery-circuit,zip32-addresses --lib recovery -- --nocapture > $R/logs/orchard_p_lib_recovery.log 2>&1
cargo test -p zakura-orchard --release --features recovery-circuit,zip32-addresses --test join_split -- --nocapture > $R/logs/orchard_p_join_split.log 2>&1
cargo test -p zakura-orchard --release --features recovery-circuit,zip32-addresses,key-switch-device,test-device-key --test key_switch_device -- --nocapture > $R/logs/orchard_p_key_switch_device.log 2>&1
echo done > $R/logs/q3.done
