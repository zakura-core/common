#!/bin/sh
# Check every Lean file here, at the fixture's size and at the key's.
#
#   ./check.sh            lane degree 6304, the 5x5 payment key
#   ./check.sh 6288       another lane degree of the same geometry
#
# Needs elan and python3. Lean 4.24.0, Std only, warnings as errors.
set -eu
cd "$(dirname "$0")"
degree="${1:-6304}"
lean="elan run leanprover/lean4:v4.24.0 lean -DwarningAsError=true"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

# The generator reproduces the checked fixture file byte for byte.
python3 gen_fold15.py --lane-degree 6384 --words 98975 | cmp - Fold15.lean

check() {
    # $1: directory holding Fold15.lean for one size. $2: its bound on the
    # challenges that succeed and $3: its lane degree, which the files below
    # name as the literals 7175 and 6384.
    (
        cd "$1"
        $lean -o Fold15.olean Fold15.lean > Fold15.log
        # In the order of their imports.
        for file in Fold15Erasures Fold15Rounds Fold15Chain Fold15Switch \
            OracleRounds Fold15Oracle Fold15List2 Fold15Init Fold15Masked \
            Fold15Opening Fold15MaskedOracle Fold15MaskedOpening Fold15Sound \
            OracleSides Fold15Sided MerkleOracle MerkleExtracts; do
            sed "s/7175/$2/g; s/6384/$3/g" "$OLDPWD/$file.lean" > "$file.lean"
            LEAN_PATH=. $lean -o "$file.olean" "$file.lean" > "$file.log"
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
    )
}

mkdir "$work/fixture" "$work/key"
cp Fold15.lean "$work/fixture/Fold15.lean"
check "$work/fixture" 7175 6384
echo "fixture (lane degree 6384): ok"

python3 gen_fold15.py --lane-degree "$degree" > "$work/key/Fold15.lean"
if [ "$degree" = 6304 ]; then
    cmp "$work/key/Fold15.lean" Fold15Key.lean
fi
successes="$(python3 gen_fold15.py --lane-degree "$degree" --table |
    awk '/^k /{print $NF}')"
check "$work/key" "$successes" "$degree"
echo "key (lane degree $degree, at most $successes challenges succeed): ok"

# The second level and the whole opening, at both sizes, and the 2x2
# payment key's first-level folds.
sh second-level/check.sh 6384
if [ "$degree" != 6384 ]; then
    sh second-level/check.sh "$degree"
fi
sh payment-2x2/check.sh
