#!/usr/bin/env bash
# With no arguments, check both release builds in separate Cargo directories.
set -euo pipefail
fv=$(cd "$(dirname "$0")/.." && pwd)
python3 "$fv/scripts/generate_basis.py" --check
python3 "$fv/scripts/bootstrap.py"
(cd "$fv" && lake build)
if (( $# == 0 )); then
    exec python3 "$fv/scripts/build_hinoki.py"
fi
mode=()
if [[ $1 == --backend ]]; then
    if (( $# < 3 )); then
        echo "Usage: $0 --backend avx2|pclmul [--stripped STRIPPED_ELF] UNSTRIPPED_ELF" >&2
        exit 2
    fi
    mode=(--backend "$2")
    shift 2
fi
if [[ $1 == --stripped ]]; then
    if (( $# != 3 )); then
        echo "Usage: $0 --stripped STRIPPED_ELF UNSTRIPPED_ELF" >&2
        exit 2
    fi
    mode+=(--require-kernel --stripped "$2")
    shift 2
fi
for elf in "$@"; do
    python3 "$fv/scripts/check_elf.py" --self-test "${mode[@]}" "$elf"
done
