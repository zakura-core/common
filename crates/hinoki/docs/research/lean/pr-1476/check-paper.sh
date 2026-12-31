#!/bin/sh
# The argument is a checkout of the World Foundation's BEEP repository.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cd "${1:?pass the BEEP checkout}"
pin=dc27243db6f5f8cb98005a5f33d8821751b20467
if [ "$(git rev-parse HEAD)" != "$pin" ]; then
    echo "Expected upstream BEEP at $pin" >&2
    exit 1
fi
cd lean
lake build BEEP.Scalar.Theorem \
    Arklib/+ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.Johnson.Agreement \
    Arklib/+ArkLib.Data.CodingTheory.JohnsonBound.Pairwise
out="$here/../build/pr-1476-paper"
mkdir -p "$out"
for module in BEEP34 DKT26 BEEPCode; do
    lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec lean "$@"' sh "$out" \
        -DwarningAsError=true -R "$here" -o "$out/$module.olean" "$here/$module.lean" \
        > "$out/$module.log" 2>&1 || {
        cat "$out/$module.log"
        exit 1
    }
    cat "$out/$module.log"
done

if sed -n 's/.*depends on axioms: \[\(.*\)\]$/\1/p' "$out"/*.log |
    tr ',' '\n' | tr -d ' ' |
    grep -v -x -e propext -e Classical.choice -e Quot.sound; then
    exit 1
fi
