#!/bin/bash
U=/tmp/claude-0/s/819529963963/scratchpad/us/impl
while [ ! -f $U/logs/orchard2.done ]; do sleep 20; done
cd $U/ws-h
export CARGO_TARGET_DIR=$U/tgt-ho
cargo test -p zakura-halo2-gadgets --release --features unstable-hinoki --lib hinoki > $U/logs/gadgets_h_hinoki.log 2>&1; echo "EXIT $?" >> $U/logs/gadgets_h_hinoki.log
cd $U/ws-c
export CARGO_TARGET_DIR=$U/tgt-c
( cargo build -p zakura-hinoki -p zakura-halo2-gadgets --target thumbv7em-none-eabihf --no-default-features --features zakura-hinoki/device-prover,zakura-halo2-gadgets/unstable-hinoki ) > $U/logs/thumb_c.log 2>&1; echo "EXIT $?" >> $U/logs/thumb_c.log
( cargo check -p zakura-hinoki --no-default-features --features device-prover ) >> $U/logs/thumb_c.log 2>&1; echo "EXIT $?" >> $U/logs/thumb_c.log
cargo test -p zakura-hinoki --release > $U/logs/hinoki_clean_final_recheck.log 2>&1; echo "EXIT $?" >> $U/logs/hinoki_clean_final_recheck.log
echo done > $U/logs/late.done
