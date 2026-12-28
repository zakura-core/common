#!/bin/bash
U=/tmp/claude-0/s/819529963963/scratchpad/us/impl
cd $U/ws-h
export CARGO_TARGET_DIR=$U/tgt-ho
cargo test -p zakura-orchard --release --features recovery-circuit,zip32-addresses --lib recovery > $U/logs/orchard_h_lib_recovery.log 2>&1; echo "EXIT $?" >> $U/logs/orchard_h_lib_recovery.log
cargo test -p zakura-orchard --release --features recovery-circuit,zip32-addresses --test join_split > $U/logs/orchard_h_join_split.log 2>&1; echo "EXIT $?" >> $U/logs/orchard_h_join_split.log
cargo test -p zakura-orchard --release --features recovery-circuit,zip32-addresses,key-switch-device,test-device-key --test key_switch_device > $U/logs/orchard_h_key_switch_device.log 2>&1; echo "EXIT $?" >> $U/logs/orchard_h_key_switch_device.log
echo done > $U/logs/orchard1.done
