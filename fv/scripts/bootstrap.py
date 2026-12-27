#!/usr/bin/env python3
"""Generate the PCLMUL proof sources and prepare the pinned BonsaiSpec module."""

import argparse
import hashlib
from pathlib import Path
import subprocess
import tempfile

from specialize_pcl import generate

FV = Path(__file__).resolve().parents[1]
REV = "8f165aa0dbd513a04cb371cb289a1f0c69ebb321"
MODULE = "BonsaiSpec/Concrete/Blake2.lean"
SHA256 = "d934bf0fc9f89c037fbe82528e5eb8923d18a5cbbb2afd459d23878b955c3f60"
DEST = FV / "deps/BonsaiSpec/.lake/src" / MODULE


def verify(path):
    if hashlib.sha256(path.read_bytes()).hexdigest() != SHA256:
        raise ValueError(f"Expected Bonsai {REV} contents in {path}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    options = parser.add_mutually_exclusive_group()
    options.add_argument("--check", action="store_true", help="verify the cache offline")
    options.add_argument("--bonsai", type=Path, help="read from a pinned Bonsai checkout")
    args = parser.parse_args()
    generate(check=args.check)
    if args.check or (DEST.exists() and args.bonsai is None):
        verify(DEST)
    else:
        DEST.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=DEST.parent) as tmp:
            path = Path(tmp) / DEST.name
            if args.bonsai is not None:
                path.write_bytes((args.bonsai / "fv" / MODULE).read_bytes())
            else:
                subprocess.run([
                    "curl", "--fail", "--location", "--silent", "--show-error",
                    "--proto", "=https", "--retry", "3", "--max-time", "60",
                    "--output", str(path),
                    f"https://raw.githubusercontent.com/valargroup/bonsai/{REV}/fv/{MODULE}",
                ], check=True)
            verify(path)
            path.replace(DEST)
    print(f"Verified {MODULE} at Bonsai {REV}")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        raise SystemExit(str(exc))
