#!/usr/bin/env bash
set -euo pipefail
unset RUSTFLAGS CARGO_ENCODED_RUSTFLAGS CARGO_BUILD_TARGET
export RAYON_NUM_THREADS=1
export CARGO_TARGET_DIR="$RUNNER_TEMP/hinoki-runtime-pclmul"
export CARGO_TERM_COLOR=never
test "$(uname -m)" = x86_64
test -z "$(rustc --print cfg | grep '^target_feature="pclmulqdq"$' || true)"
git log -2 --format='%h %s'
lscpu | grep -E '^Architecture:|^Model name:'
rustc --version

build() {
    local mode=$1
    shift
    cargo build --locked --release -p zakura-orchard --features "recovery-circuit$*" --lib
    rustc --edition 2024 -O benchmark-probe/recovery.rs \
      -L "dependency=$CARGO_TARGET_DIR/release/deps" \
      --extern "orchard=$CARGO_TARGET_DIR/release/liborchard.rlib" -o "$RUNNER_TEMP/recovery-$mode"
}
build portable
build pclmul ,hinoki/runtime-pclmul
rustc --edition 2024 -O benchmark-probe/field.rs -o "$RUNNER_TEMP/field-portable"
rustc --edition 2024 -O --cfg 'feature="runtime-pclmul"' benchmark-probe/field.rs -o "$RUNNER_TEMP/field-pclmul"

python3 - <<'PY'
from collections import defaultdict
from statistics import median
import os
import subprocess

temp = os.environ["RUNNER_TEMP"]
cpu = str(min(os.sched_getaffinity(0)))
print(f"pinned_cpu={cpu}", flush=True)
for case, rounds in [("field", 8), ("recovery", 2)]:
    samples = defaultdict(list)
    checksums = set()
    for round_id in range(rounds):
        order = ("portable", "pclmul")
        for mode in order[::(-1 if round_id % 2 else 1)]:
            output = subprocess.check_output(["taskset", "-c", cpu, f"{temp}/{case}-{mode}"], text=True)
            for line in output.strip().splitlines():
                value, *checksum = line.split(",")
                checksums.update(checksum)
                samples[mode].append(float(value))
                print(f"{case},{round_id},{mode},{line}", flush=True)
    if case == "field":
        assert len(checksums) == 1, checksums
    base, runtime = (median(samples[k]) for k in ("portable", "pclmul"))
    print(f"median {case} portable={base:.3f} pclmul={runtime:.3f} speedup={base/runtime:.3f}x", flush=True)
PY
