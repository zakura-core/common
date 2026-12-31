#!/bin/sh
set -eu
cd "$(dirname "$0")"

if [ ! -f ../build/6304/Fold15List2.olean ] ||
    [ ! -f ../build/6304/OracleSides.olean ] ||
    [ ! -f ../build/6304/MerkleOracle.olean ] ||
    [ ! -f ../build/6304/MerkleStable.olean ]; then
    sh ../check.sh 6304
fi

out=../build/pr-1476
mkdir -p "$out"
python3 export_policy.py policy-rows.txt > "$out/Dkt26Policy.lean"
cmp Dkt26Policy.lean "$out/Dkt26Policy.lean"
export LEAN_PATH="../build/6304:$out"
for module in Dkt26Fold Dkt26Policy Dkt26Transfers Dkt26Model Dkt26Link Dkt26Trace \
    Dkt26Sound Dkt26Memo Dkt26Oracle Dkt26Names Dkt26Frames Dkt26Attempts \
    Dkt26Register Dkt26AttemptData Dkt26Work; do
    elan run leanprover/lean4:v4.24.0 lean -DwarningAsError=true \
        -o "$out/$module.olean" "$module.lean" > "$out/$module.log" 2>&1 || {
        cat "$out/$module.log"
        exit 1
    }
    cat "$out/$module.log"
done

if grep -E '\bsorry\b|^[[:space:]]*axiom\b' ./*.lean; then
    exit 1
fi
if sed -n 's/.*depends on axioms: \[\(.*\)\]$/\1/p' "$out"/*.log |
    tr ',' '\n' | tr -d ' ' |
    grep -v -x -e propext -e Classical.choice -e Quot.sound; then
    exit 1
fi
