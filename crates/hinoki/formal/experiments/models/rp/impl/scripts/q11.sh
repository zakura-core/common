#!/bin/bash
# final check: a fresh copy of the repository + rule_p80.diff (git apply) + the 5 fixtures
R=/tmp/claude-0/s/819529963963/scratchpad/rp/impl
rm -rf $R/ws-check; mkdir -p $R/ws-check; cd /home/user/common; tar -c --exclude=./target --exclude=./.git --exclude=.lake --exclude=./crates/hinoki/formal . | tar -x -C $R/ws-check
cd $R/ws-check
{ git init -q . 2>&1 | head -1; git apply --check $R/rule_p80.diff && echo "git apply --check: ok"; git apply $R/rule_p80.diff && echo "git apply: ok"
cp $R/fixtures-ruleP/* crates/hinoki/src/proof/tests/
diff -rq $R/final/b/crates/hinoki/src crates/hinoki/src && echo "tree equals final/b + fixtures: $(diff -rq $R/final/b/crates/hinoki/src crates/hinoki/src | wc -l) differences"
cargo fmt -p zakura-hinoki --check > /dev/null 2>&1; echo "cargo fmt --check exit $?"
CARGO_TARGET_DIR=$R/tgt-check cargo test -p zakura-hinoki --release 2>&1 | grep 'test result\|FAILED\|^error'
CARGO_TARGET_DIR=$R/tgt-check cargo clippy -p zakura-hinoki --release --all-targets 2>&1 | grep -c 'compact_mask.rs\|beep/mod.rs' | sed 's/^/clippy lines naming the two changed files: /'
} > $R/logs/final_check.log 2>&1
echo done >> $R/logs/final_check.log
