#!/bin/sh
# Check every Lean file here.
#
#   ./check.sh            both sizes: the fixture (lane degree 6384) and
#                         the 5x5 payment key (6304); then the 2x2 folds
#   ./check.sh 6304       one size only
#
# Needs elan and python3. Lean 4.24.0, Std only, warnings as errors. Each
# size is built in build/<lane degree>/, in the order of the imports. The
# whole run takes about ten minutes.
set -eu
cd "$(dirname "$0")"
here="$(pwd)"
lean="elan run leanprover/lean4:v4.24.0 lean -DwarningAsError=true"

# The generator reproduces the checked fixture file byte for byte.
python3 gen_fold15.py --lane-degree 6384 --words 98975 | cmp - Fold15.lean
# The key's file is the generator's output.
python3 gen_fold15.py --lane-degree 6304 | cmp - Fold15Key.lean

first="Fold15Erasures Fold15Rounds Fold15Chain Fold15Switch OracleRounds
    Fold15Oracle Fold15List2 Fold15Init Fold15Masked Fold15Opening
    Fold15MaskedOracle Fold15MaskedOpening Fold15Sound OracleSides
    Fold15Sided MerkleOracle MerkleExtracts MerkleStable Multiproof
    MultiproofOpened"
second="L2Fold15 L2Fold15Rounds L2Fold15Chain L2Fold15Oracle L2Final
    L2Reject L2Opening L2Bridge L2Sound"
joins="L2Sided OpeningHash"
masked="L2Fold15Erasures L2Fold15Masked L2MaskedFinal L2Fold15MaskedOracle
    L2MaskedOpening L2MaskedBridge L2MaskedSound"
last="FullHash FullSided BeepSound RootPoints RootInstances"

size() {
    d1="$1"
    d2=$((d1 / 16))
    out="build/$d1"
    rm -rf "$out"
    mkdir -p "$out"
    python3 gen_fold15.py --lane-degree "$d1" > "$out/Fold15.lean"
    # The bound on the challenges that succeed, which the files name as the
    # literal 7175, as they name the lane degree as 6384.
    k="$(python3 gen_fold15.py --lane-degree "$d1" --table | awk '/^k /{print $NF}')"
    for f in $first; do
        sed "s/7175/$k/g; s/6384/$d1/g" "$f.lean" > "$out/$f.lean"
    done
    python3 second-level/gen_l2.py --lane-degree "$d2" --out "$out" > /dev/null
    for f in $joins $last; do
        sed "s/6384/$d1/g; s/399/$d2/g" "joins/$f.lean" > "$out/$f.lean"
    done
    python3 second-level-masked/gen_j1.py --lane-degree "$d2" --out "$out" > /dev/null
    (
        cd "$out"
        for f in Fold15 $first $second $joins $masked $last; do
            LEAN_PATH=. $lean -o "$f.olean" "$f.lean" > "$f.log"
        done
        if grep -l sorryAx ./*.log; then
            echo "a proof is incomplete" >&2
            exit 1
        fi
        if grep -h "depends on axioms" ./*.log |
            sed 's/.*depends on axioms: \[//; s/\]$//' | tr ',' '\n' | tr -d ' ' |
            grep -v -x -e propext -e Classical.choice -e Quot.sound; then
            echo "an axiom beyond the standard three" >&2
            exit 1
        fi
        if grep -n "sorry\|^axiom" ./*.lean; then
            echo "sorry or axiom in a source" >&2
            exit 1
        fi
    )
    echo "lane degree $d1 (second level $d2): ok, $(ls "$out"/*.olean | wc -l | tr -d ' ') files"
}

if [ $# -gt 0 ]; then
    size "$1"
else
    size 6384
    size 6304
    sh payment-2x2/check.sh
fi
