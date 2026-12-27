#!/usr/bin/env bash
# With no ELF arguments, link and inspect the Hinoki proof-system executable.
# Read the path from Cargo so a warm cache and CARGO_TARGET_DIR both work.
set -euo pipefail
fv=$(cd "$(dirname "$0")/.." && pwd)
python3 "$fv/scripts/generate_basis.py" --check
python3 "$fv/scripts/bootstrap.py"
(cd "$fv" && lake build)
mode=()
if (( $# == 0 )); then
    elf=$(
        cd "$fv/.."
        RUSTFLAGS='-C target-feature=+pclmulqdq,+avx2,+vpclmulqdq' \
            cargo build --locked --release -p zakura-hinoki \
            --features experimental-field --target x86_64-unknown-linux-gnu \
            --bin hinoki-self-check --message-format=json-render-diagnostics |
        python3 -c '
import json, sys
path, = (x["executable"] for x in map(json.loads, sys.stdin)
         if x.get("executable") and x["target"]["name"] == "hinoki-self-check")
print(path)'
    )
    set -- "$elf"
    mode=(--require-kernel --test-strip)
elif [[ $1 == --stripped ]]; then
    if (( $# != 3 )); then
        echo "Usage: $0 --stripped STRIPPED_ELF UNSTRIPPED_ELF" >&2
        exit 2
    fi
    mode=(--require-kernel --stripped "$2")
    shift 2
fi
for elf in "$@"; do
    python3 "$fv/scripts/check_elf.py" --self-test "${mode[@]}" "$elf"
done
