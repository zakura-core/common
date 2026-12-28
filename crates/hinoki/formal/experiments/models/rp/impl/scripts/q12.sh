#!/bin/bash
# the two bare-metal CI builds (ci.yml l.1141 and l.1239) on the rule-P tree
R=/tmp/claude-0/s/819529963963/scratchpad/rp/impl
cd $R/ws-p; export CARGO_TARGET_DIR=$R/tgt-p-thumb
{
echo "### cargo build -p zakura-hinoki -p zakura-halo2-gadgets --target thumbv7em-none-eabihf --no-default-features --features zakura-hinoki/device-prover,zakura-halo2-gadgets/unstable-hinoki"
cargo build -p zakura-hinoki -p zakura-halo2-gadgets --target thumbv7em-none-eabihf --no-default-features --features zakura-hinoki/device-prover,zakura-halo2-gadgets/unstable-hinoki 2>&1 | grep '^error\|Finished' | head -5; echo "exit ${PIPESTATUS[0]}"
echo "### cargo build -p zakura-orchard --no-default-features --features backend-halo2,key-switch-device --target thumbv7em-none-eabihf"
cargo build -p zakura-orchard --no-default-features --features backend-halo2,key-switch-device --target thumbv7em-none-eabihf 2>&1 | grep '^error\|Finished' | head -5; echo "exit ${PIPESTATUS[0]}"
} > $R/logs/thumb_p.log 2>&1
echo done >> $R/logs/thumb_p.log
