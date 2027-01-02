"""Build or inspect the two Hinoki x86 executables covered by Audit.Shifted."""

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import shifted_callers
import shifted_scalar
import shifted_sites
from elf import check_stripped

ROOT = Path(__file__).resolve().parents[2]
TARGET = "x86_64-unknown-linux-gnu"
FLAGS = {"avx2": "+pclmulqdq,+avx2,+vpclmulqdq", "pclmul": "+pclmulqdq"}


def link(profile, target):
    env = os.environ.copy()
    env.pop("CARGO_ENCODED_RUSTFLAGS", None)
    env["RUSTFLAGS"] = "-C target-feature=" + FLAGS[profile]
    cmd = ["cargo"]
    if profile == "pclmul":
        # Preserve the callable helper boundaries in the fallback executable.
        cmd.extend(["--config", "profile.release.package.zakura-hinoki.codegen-units=20"])
    cmd.extend(["build", "--locked", "--release", "-p", "zakura-hinoki",
                "--features", "experimental-field", "--target", TARGET,
                "--bin", "hinoki-self-check", "--target-dir", target])
    subprocess.run(cmd, cwd=ROOT, env=env, check=True)
    return target / TARGET / "release/hinoki-self-check"


def check(paths):
    shifted_scalar.check(*paths, test=True)
    shifted_callers.check(*paths, test=True)
    shifted_sites.check(*paths, test=True)
    with tempfile.TemporaryDirectory() as tmp:
        for path in paths:
            stripped = Path(tmp) / "stripped"
            subprocess.run(["strip", "--strip-all", "-o", stripped, path], check=True)
            check_stripped(path.read_bytes(), stripped.read_bytes())
    print("Checked both executables and their stripped loadable bytes")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--images", type=Path, nargs=2, metavar=("AVX2", "PCLMUL"))
    args = parser.parse_args()
    if args.images:
        check(args.images)
        return
    out = ROOT / "target/fv-release"
    out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        staged = []
        for name in FLAGS:
            binary = link(name, out.parent / f"fv-{name}")
            staged.append(Path(shutil.copy2(binary, Path(tmp) / f"hinoki-self-check-{name}")))
        check(staged)
        for binary in staged:
            print(f"Verified {binary.replace(out / binary.name)}")


if __name__ == "__main__":
    main()
