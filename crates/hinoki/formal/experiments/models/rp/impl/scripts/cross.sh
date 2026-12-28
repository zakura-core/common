#!/bin/bash
T=/tmp/claude-0/s/819529963963/scratchpad/rp/impl/ws-3072/crates/hinoki/src/proof/tests
cp /tmp/claude-0/s/819529963963/scratchpad/rp/impl/fixtures-ruleP/* $T/
cd /tmp/claude-0/s/819529963963/scratchpad/rp/impl/ws-3072 && CARGO_TARGET_DIR=/tmp/claude-0/s/819529963963/scratchpad/rp/impl/tgt-3072 cargo test -p zakura-hinoki --release --lib -- pinned_proof aligned_key_digests prepared_verifier_accepts known_answers 2>&1 | grep 'test \|assertion\|result' | cut -c1-170 > /tmp/claude-0/s/819529963963/scratchpad/rp/impl/logs/hinoki_3072stock_verifier_ruleP_fixtures.log
cp /tmp/claude-0/s/819529963963/scratchpad/rp/impl/fixtures-stock3072/* $T/
echo done >> /tmp/claude-0/s/819529963963/scratchpad/rp/impl/logs/hinoki_3072stock_verifier_ruleP_fixtures.log
