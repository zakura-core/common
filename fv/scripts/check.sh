#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
lake build
lake env python3 scripts/check_pclmul.py
