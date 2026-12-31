#!/bin/sh
# Generate and check the 2x2 payment key's first level: the base development
# and the three-message rounds, for the first three folds (six DEEP samples)
# and for the last fold (five). Needs elan and python3.
set -eu
cd "$(dirname "$0")"
lean="elan run leanprover/lean4:v4.24.0 lean -DwarningAsError=true"
python3 gen_key2.py --part early > Fold15Key2.lean
python3 gen_key2.py --part last > Fold15Key2Last.lean
for part in early last; do
    rm -rf "k2/$part"
    mkdir -p "k2/$part"
    if [ "$part" = early ]; then cp Fold15Key2.lean k2/early/Fold15.lean
    else cp Fold15Key2Last.lean k2/last/Fold15.lean; fi
    (
        cd "k2/$part"
        $lean -o Fold15.olean Fold15.lean > Fold15.log
        python3 ../../mk_rounds2.py "$part" > Fold15Rounds.lean
        LEAN_PATH=. $lean -o Fold15Rounds.olean Fold15Rounds.lean > Fold15Rounds.log
        if grep -l sorryAx ./*.log; then echo "a proof is incomplete" >&2; exit 1; fi
        if grep -h "depends on axioms" ./*.log |
            sed 's/.*depends on axioms: \[//; s/\]$//' | tr ',' '\n' | tr -d ' ' |
            grep -v -x -e propext -e Classical.choice -e Quot.sound; then
            echo "an axiom beyond the standard three" >&2; exit 1
        fi
    )
    echo "2x2 $part: ok"
done
