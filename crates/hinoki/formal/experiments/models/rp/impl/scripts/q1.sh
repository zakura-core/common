#!/bin/bash
R=/tmp/claude-0/s/819529963963/scratchpad/rp/impl
cd $R/ws-3072 && CARGO_TARGET_DIR=$R/tgt-3072 cargo test -p zakura-hinoki --release > $R/logs/hinoki_tests_3072.log 2>&1
cd $R/ws-p && CARGO_TARGET_DIR=$R/tgt-p cargo test -p zakura-hinoki --release > $R/logs/hinoki_tests_p_stockfixtures.log 2>&1
echo done > $R/logs/q1.done
