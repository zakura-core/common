#!/bin/bash
R=/tmp/claude-0/s/819529963963/scratchpad/rp/impl
cd $R/ws-p
{
for f in "--no-default-features" "--no-default-features --features device-prover" "--features device-key" "--features device-key,device-prover" "--features merkle-batches,xof-batches,parallel-projection,unstable-temporary-products"; do
  echo "### cargo check -p zakura-hinoki $f"; CARGO_TARGET_DIR=$R/tgt-p cargo check -p zakura-hinoki $f 2>&1 | grep -v '^warning\|^ *|\|^ *-->\|^$\|^ *=' | tail -4; echo "exit ${PIPESTATUS[0]}"
done
echo "### cargo test -p zakura-hinoki --release --features device-key,device-prover"
CARGO_TARGET_DIR=$R/tgt-p cargo test -p zakura-hinoki --release --features device-key,device-prover 2>&1 | grep 'test result\|FAILED\|failed\|Running'
} > $R/logs/hinoki_features_p.log 2>&1
cd $R/rank
for v in 2048 3072 p; do HINOKI_X4_REPLAY=1 HINOKI_SRC=$R/ws-$v/crates/hinoki/src CARGO_TARGET_DIR=$R/tgt-h$v cargo build --release > $R/logs/harness_build_$v.log 2>&1; echo "harness $v exit $?" >> $R/logs/q2.status; done
echo done > $R/logs/q2.done
