"""Build a fixed driver against a clean copy of each requested Common commit."""

import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True, timeout=90).strip()


def snapshot(commit, directory):
    directory.mkdir()
    archive = directory / "source.tar"
    git("archive", "--format=tar", "-o", archive, commit)
    subprocess.run(["tar", "-xf", archive], cwd=directory, check=True, timeout=60)
    archive.unlink()


def compile_driver(directory, target, workers, sha3=False):
    """Use Cargo's locked Orchard library without editing either workspace."""
    features = ["recovery-circuit"]
    if workers > 1:
        features.append("multicore")
    ios = target.startswith("aarch64-apple-ios")
    flags = ["-C", "target-feature=+sha3"] if sha3 else []
    env = dict(os.environ, RUSTFLAGS=" ".join(flags))
    env.pop("CARGO_ENCODED_RUSTFLAGS", None)
    if ios:
        env["IPHONEOS_DEPLOYMENT_TARGET"] = "16.0"
    subprocess.run(
        [
            "cargo", "build", "--locked", "--release", "--target", target,
            "--target-dir", "target", "--lib", "-p", "zakura-orchard",
            "--no-default-features", "--features", ",".join(features),
        ],
        cwd=directory, env=env, check=True, timeout=1800,
    )
    release = directory / "target" / target / "release"
    deps = release / "deps"
    driver = release / ("libmeasure.a" if ios else "measure")
    command = [
        "rustc", HERE / "measure.rs", "--edition=2021", "-O", "--target", target,
        "--extern", f"orchard={release / 'liborchard.rlib'}",
        "-L", f"dependency={directory / 'target/release/deps'}",
        "-L", f"dependency={deps}", "-o", driver, *flags,
    ]
    if ios:
        command.extend(["--crate-type", "staticlib"])
    if workers > 1:
        (rayon,) = deps.glob("librayon-*.rlib")
        command.extend(["--cfg", "multicore", "--extern", f"rayon={rayon}"])
    subprocess.run(command, cwd=directory, env=env, check=True, timeout=300)
    return driver
