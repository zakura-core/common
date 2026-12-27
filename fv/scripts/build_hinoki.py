#!/usr/bin/env python3
"""Build, check and retain two distinct Hinoki release executables."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
FEATURES = {"avx2": "+pclmulqdq,+avx2,+vpclmulqdq", "pclmul": "+pclmulqdq"}


def build(backend, target_dir):
    env = os.environ.copy()
    env.pop("CARGO_ENCODED_RUSTFLAGS", None)
    env["RUSTFLAGS"] = "-C target-feature=" + FEATURES[backend]
    command = ["cargo", "build", "--locked", "--release", "-p", "zakura-hinoki",
               "--features", "experimental-field", "--target", "x86_64-unknown-linux-gnu",
               "--bin", "hinoki-self-check", "--target-dir", target_dir,
               "--message-format=json-render-diagnostics"]
    result = subprocess.run(command, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                            text=True, check=True)
    (path,) = (item["executable"] for item in map(json.loads, result.stdout.splitlines())
               if item.get("executable") and item["target"]["name"] == "hinoki-self-check")
    return Path(path)


def main():
    metadata = subprocess.check_output(
        ["cargo", "metadata", "--no-deps", "--format-version", "1", "--locked"], cwd=ROOT)
    target = Path(json.loads(metadata)["target_directory"])
    release = target / "fv-release"
    release.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=release) as folder:
        checked = []
        for backend in FEATURES:
            print(f"Linking Hinoki for {backend}", flush=True)
            binary = build(backend, target if backend == "avx2" else target / "fv-pclmul")
            staged = Path(folder) / f"hinoki-self-check-{backend}"
            shutil.copy(binary, staged)
            subprocess.run([sys.executable, Path(__file__).with_name("check_elf.py"),
                            "--self-test", "--test-strip", "--backend", backend, staged], check=True)
            checked.append(staged)
        # Neither release name is updated until both builds pass.
        for path in checked:
            destination = release / path.name
            path.replace(destination)
            print(f"Verified executable {destination}")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        raise SystemExit(f"Hinoki release check failed: {exc}")
