#!/bin/bash
R=/tmp/claude-0/s/819529963963/scratchpad/rp/impl
while [ ! -f $R/logs/q3.done ]; do sleep 5; done
for v in 3072 2048; do
  cd $R/ti-$v && CARGO_TARGET_DIR=$R/tgt-ti-$v cargo test -p zakura-orchard --release --features recovery-circuit,zip32-addresses --lib --no-run > $R/logs/orchard_build_$v.log 2>&1
  echo "build $v exit $?" >> $R/logs/q8.status
done
echo done > $R/logs/q8.done
