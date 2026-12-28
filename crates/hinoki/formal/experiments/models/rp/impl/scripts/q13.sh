#!/bin/bash
R=/tmp/claude-0/s/819529963963/scratchpad/rp/impl
while [ ! -f $R/logs/q10.done ]; do sleep 5; done
cd $R/ti-p; RP_TIME=1 CARGO_TARGET_DIR=$R/tgt-ti-p cargo test --release -p zakura-halo2-gadgets --features unstable-hinoki,hinoki/multicore --lib -- hinoki --nocapture > $R/logs/gadgets_p_hinoki.log 2>&1
echo done > $R/logs/q13.done
