#!/usr/bin/env python3
"""Populate Lake's Lean sources, checking every file against sources.lock.

The Isa subset is the import closure of Isa.LinkSound, Isa.Example and
Isa.Sym.Sound (anthropics/crypto-notes, MIT OR CC0-1.0). The only Bonsai
dependency is its pure BLAKE2 specification (valargroup/bonsai, Apache-2.0).
Both are used unmodified. No upstream build scripts or oleans are fetched.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
from pathlib import Path
import subprocess
import tempfile

FV = Path(__file__).resolve().parents[1]
CACHE = FV / ".lake/model"
MODEL = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
BONSAI = "8f165aa0dbd513a04cb371cb289a1f0c69ebb321"


def verify(path, digest):
    if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
        raise ValueError(f"SHA-256 mismatch for {path}")


def install(line, args):
    digest, name = line.split()
    if name.startswith("Isa/"):
        repo, rev, local = "anthropics/crypto-notes", MODEL, args.crypto_notes
        source = f"notes/000015-processor-model/lean/{name}"
    elif name == "BonsaiSpec/Concrete/Blake2.lean":
        repo, rev, local = "valargroup/bonsai", BONSAI, args.bonsai
        source = f"fv/{name}"
    else:
        raise ValueError(f"unknown upstream for {name}")

    dest = CACHE / name
    if ".." in Path(name).parts or not dest.resolve().is_relative_to(CACHE.resolve()):
        raise ValueError(f"invalid cache path {name}")
    if args.check or dest.exists():
        verify(dest, digest)
        return

    dest.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=dest.parent) as folder:
        tmp = Path(folder) / dest.name
        if local is not None:
            tmp.write_bytes((local / source).read_bytes())
        else:
            subprocess.run([
                "curl", "--fail", "--location", "--silent", "--show-error",
                "--proto", "=https", "--retry", "3", "--max-time", "60",
                "--output", str(tmp),
                f"https://raw.githubusercontent.com/{repo}/{rev}/{source}",
            ], check=True)
        verify(tmp, digest)
        tmp.replace(dest)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="only verify the cache offline")
    parser.add_argument("--crypto-notes", type=Path, help="read model sources from this checkout")
    parser.add_argument("--bonsai", type=Path, help="read BLAKE2 from this checkout")
    args = parser.parse_args()
    lines = (FV / "sources.lock").read_text().splitlines()
    with ThreadPoolExecutor(max_workers=6) as pool:
        list(pool.map(lambda line: install(line, args), lines))
    print(f"Verified {len(lines)} pinned Lean sources")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        raise SystemExit(str(exc))
