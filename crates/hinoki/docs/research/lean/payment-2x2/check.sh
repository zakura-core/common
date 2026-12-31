#!/bin/sh
# Generate and check the 2x2 payment key's first level and its switch.
#   sh check.sh
# Needs elan and python3, and beside this directory the first level's
# sources (Fold15.lean, Fold15Rounds.lean, Fold15Chain.lean,
# Fold15Erasures.lean, Fold15Switch.lean, Fold15List2.lean, gen_fold15.py).
# Lean 4.24.0, Std only, warnings as errors.
set -eu
cd "$(dirname "$0")"
out=out
rm -rf "$out"
python3 gen_level2.py --out "$out"
(
    cd "$out"
    for f in Fold15 Fold15Rounds Fold15Chain Fold15L Fold15LRounds Level2x2 \
        Fold15LErasures Fold15LSwitch Fold15LList2 Switch2x2; do
        LEAN_PATH=. elan run leanprover/lean4:v4.24.0 lean -DwarningAsError=true \
            -o "$f.olean" "$f.lean" > "$f.log"
    done
    if grep -l sorryAx ./*.log; then echo "a proof is incomplete" >&2; exit 1; fi
    if grep -h "depends on axioms" ./*.log |
        sed 's/.*depends on axioms: \[//; s/\]$//' | tr ',' '\n' | tr -d ' ' |
        grep -v -x -e propext -e Classical.choice -e Quot.sound; then
        echo "an axiom beyond the standard three" >&2; exit 1
    fi
    if grep -n "sorry\|^axiom" ./*.lean; then echo "sorry or axiom in a source" >&2; exit 1; fi
)
echo "2x2 payment key, first level and switch: ok"
