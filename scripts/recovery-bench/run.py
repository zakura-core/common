"""Run the same Recovery benchmark on one or two local Git revisions."""

import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import statistics
import subprocess
import tempfile

from build import HERE, compile_driver, git, snapshot
import ios


def options(argv):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("revision")
    parser.add_argument("candidate", nargs="?")
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--samples", type=int, default=10, help="warm samples per pass")
    parser.add_argument("--workers", type=int, default=1)
    device = parser.add_mutually_exclusive_group()
    device.add_argument("--device", help="iPhone identifier from devicectl")
    device.add_argument("--simulator", help="booted simulator UUID")
    parser.add_argument("--profile", type=Path, help="local wildcard development profile")
    parser.add_argument("--identity", help="local Apple Development signing identity")
    parser.add_argument("--sha3", action="store_true", help="require SHA3 on the physical iPhone")
    args = parser.parse_args(argv)
    if args.samples < 1 or args.workers < 1:
        parser.error("samples and workers must be positive")
    if args.device and not (args.profile and args.identity):
        parser.error("--device requires --profile and --identity")
    if not args.device and (args.profile or args.identity or args.sha3):
        parser.error("signing and --sha3 require --device")
    return args


def harness_digest():
    digest = hashlib.sha256()
    for name in ("run.py", "build.py", "ios.py", "measure.rs", "App.m"):
        digest.update((HERE / name).read_bytes())
    return digest.hexdigest()


def build(directory, commit, host, args):
    snapshot(commit, directory)
    executable = compile_driver(directory, host, args.workers)
    app = None
    if args.device or args.simulator:
        target = "aarch64-apple-ios-sim" if args.simulator else "aarch64-apple-ios"
        app = ios.package(compile_driver(directory, target, args.workers, args.sha3), args)
    return executable, app


def read_samples(path, count):
    with path.open() as stream:
        rows = list(csv.DictReader(stream))
    if [int(row["index"]) for row in rows] != list(range(count + 1)):
        raise ValueError(f"incomplete or unordered samples in {path}")
    return rows[1:]


def measure(executable, app, output, args):
    def local(mode):
        subprocess.run(
            [executable, mode, output, str(args.samples), str(args.workers)],
            env=dict(os.environ, RAYON_NUM_THREADS=str(args.workers)),
            check=True, timeout=600,
        )

    if app:
        ios.prove(app, output, args)
    else:
        output.mkdir()
        local("prove")
    proofs = read_samples(output / "prove.csv", args.samples)
    local("verify")
    checks = read_samples(output / "verify.csv", args.samples)
    for proof, check in zip(proofs, checks, strict=True):
        if any(proof[key] != check[key] for key in ("bytes", "packed_words")):
            raise ValueError(f"inconsistent proof or domain size in {output}")
        yield [proof["index"], proof["ms"], check["ms"], proof["bytes"], proof["packed_words"]]


def main(argv=None):
    args = options(argv)
    commits = [git("rev-parse", "--verify", "--end-of-options", ref + "^{commit}")
               for ref in (args.revision, args.candidate) if ref]
    if len(set(commits)) != len(commits):
        raise SystemExit("Both revisions resolve to the same commit.")
    # A snapshot's toolchain file must not silently change the compiler between runs.
    os.environ["RUSTUP_TOOLCHAIN"] = subprocess.check_output(
        ["rustup", "show", "active-toolchain"], cwd=HERE, text=True, timeout=30,
    ).split()[0]
    compiler = subprocess.check_output(["rustc", "-vV"], text=True, timeout=30)
    host = next(line.split()[1] for line in compiler.splitlines() if line.startswith("host:"))
    args.output = args.output.resolve()
    args.output.mkdir(parents=True, mode=0o700)
    metadata = {
        "commits": commits, "driver_checkout": git("rev-parse", "HEAD"),
        "harness_sha256": harness_digest(), "rustc": compiler,
        "prover": "iphone" if args.device else "simulator" if args.simulator else "host",
        "workers": args.workers, "samples_per_pass": args.samples, "ios_sha3": args.sha3,
    }
    (args.output / "settings.json").write_text(json.dumps(metadata, indent=2) + "\n")
    with tempfile.TemporaryDirectory() as scratch:
        builds = {sha: build(Path(scratch) / sha, sha, host, args) for sha in commits}
        rows = []
        orders = [commits, commits[::-1]] if args.candidate else [commits]
        for number, order in enumerate(orders, start=1):
            for sha in order:
                output = args.output / f"{number}-{sha[:12]}"
                print(f"Pass {number}, measuring {sha[:12]}", flush=True)
                for sample in measure(*builds[sha], output, args):
                    rows.append([sha, number, *sample])

    if harness_digest() != metadata["harness_sha256"]:
        raise SystemExit("Driver changed during the run. Discard these measurements.")
    with (args.output / "timings.csv").open("x", newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(["commit", "pass", "index", "prove_ms", "verify_ms", "bytes", "packed_words"])
        writer.writerows(rows)
    for sha in commits:
        group = [row for row in rows if row[0] == sha]
        prove, verify, size, words = [statistics.median(float(row[i]) for row in group)
                                      for i in range(3, 7)]
        print(f"{sha[:12]} n={len(group)} median prove={prove:.2f} ms verify={verify:.2f} ms "
              f"bytes={size:g} packed_words={words:.0f}")


if __name__ == "__main__":
    main()
