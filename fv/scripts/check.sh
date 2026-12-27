#!/usr/bin/env bash
# Run from any directory. With no ELF, link the pilot's
# AVX2 build and take the path from Cargo, including on a warm cache.
set -euo pipefail
fv=$(cd "$(dirname "$0")/.." && pwd)
python3 "$fv/scripts/bootstrap.py"
(cd "$fv" && lake build)
if (( $# == 0 )); then
    elf=$(
        cd "$fv/.."
        RUSTFLAGS='-C target-feature=+pclmulqdq,+avx2,+vpclmulqdq' \
            cargo build --locked --release -p zakura-halo2-gadgets \
            --features unstable-hinoki,hinoki/experimental-field \
            --target x86_64-unknown-linux-gnu --bench bonsai_blake2b \
            --message-format=json-render-diagnostics |
        python3 -c '
import json, sys
path, = (x["executable"] for x in map(json.loads, sys.stdin)
         if x.get("executable") and x["target"]["name"] == "bonsai_blake2b")
print(path)'
    )
    set -- "$elf"
fi
for elf in "$@"; do
    python3 "$fv/scripts/check_elf.py" --self-test "$elf"
done
