#!/bin/sh
# Check every file of the second level and its join with the first level,
# at one first-level lane degree (6384 fixture, 6304 the 5x5 key).
#   sh check.sh 6384    sh check.sh 6304
# Builds the first level's modules for that size in out<degree>/ as
# check.sh of the research branch does (the generated base, the dependents
# with the literals 7175 and 6384 replaced), then the second level's.
set -eu
cd "$(dirname "$0")"
d1="${1:-6384}"
d2=$((d1 / 16))
out="out$d1"
lean="elan run leanprover/lean4:v4.24.0 lean -DwarningAsError=true"
rm -rf "$out"; mkdir "$out"
python3 ../gen_fold15.py --base ../Fold15.lean --lane-degree "$d1" > "$out/Fold15.lean"
k="$(python3 ../gen_fold15.py --base ../Fold15.lean --lane-degree "$d1" --table | awk '/^k /{print $NF}')"
first="Fold15Erasures Fold15Rounds Fold15Chain Fold15Switch OracleRounds Fold15Oracle Fold15List2 Fold15Init Fold15Masked Fold15Opening Fold15MaskedOracle Fold15MaskedOpening Fold15Sound"
for f in $first; do
    sed "s/7175/$k/g; s/6384/$d1/g" "../$f.lean" > "$out/$f.lean"
done
python3 gen_l2.py --lane-degree "$d2" --out "$out" > /dev/null
second="L2Fold15 L2Fold15Rounds L2Fold15Chain L2Fold15Oracle L2Final L2Reject L2Opening L2Bridge L2Sound"
(
    cd "$out"
    for f in Fold15 $first $second; do
        LEAN_PATH=. $lean -o "$f.olean" "$f.lean" > "$f.log"
    done
    if grep -l sorryAx ./*.log; then echo "a proof is incomplete" >&2; exit 1; fi
    if grep -h "depends on axioms" ./*.log |
        sed 's/.*depends on axioms: \[//; s/\]$//' | tr ',' '\n' | tr -d ' ' |
        grep -v -x -e propext -e Classical.choice -e Quot.sound; then
        echo "an axiom beyond the standard three" >&2; exit 1
    fi
    if grep -n "sorry\|^axiom" ./L2*.lean; then echo "sorry or axiom in a source" >&2; exit 1; fi
)
echo "both levels, first-level lane degree $d1 (second $d2): ok"
