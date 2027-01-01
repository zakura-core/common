#!/usr/bin/env bash
set -euo pipefail

fv=$(cd "$(dirname "$0")/.." && pwd)
(
  cd "$fv"
  lake env lean --run scripts/Layers.lean
  lake build
  lake env python3 scripts/check_pclmul.py
)
python3 "$fv/scripts/check_shifted.py" "$@"
