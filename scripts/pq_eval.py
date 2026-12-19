#!/usr/bin/env python3
"""Check frozen examples and replay the deterministic differential corpus."""
import argparse
import os
import re
import shlex
import subprocess
import sys
from pathlib import Path

import pq_bench
from zip248.pq_signed import verify_file

ROOT = Path(__file__).resolve().parents[1]
FUZZ = ROOT / "crates/zcash_primitives/fuzz"
CARGO = ["--locked", "-p", "zakura-primitives", "--features", "transparent-inputs,test-dependencies,non-standard-fees"]


def run(command, *, cwd=ROOT, env=None, capture=False):
    print("+", shlex.join(command), flush=True)
    return subprocess.run(command, cwd=cwd, env=env, check=True, text=True, capture_output=capture)


def check_wallet_paths(output):
    required = {"individual_external", "individual_pczt", "shared_external", "shared_pczt"}
    completed = set(re.findall(r"^completed (\w+) [1-9]\d*$", output, re.M))
    missing = sorted(required - completed)
    if missing:
        raise ValueError(f"wallet replay did not complete: {', '.join(missing)}")


def replay():
    run(["cargo", "build", "--release", "--locked", "--bin", "pq_fuzz_tool"], cwd=FUZZ)
    env = dict(os.environ, PQ_FUZZ_SEED="0")
    env.pop("PQ_FUZZ_PLANT", None)
    env.pop("BONSAI_SOAK_DIR", None)
    command = ["cargo", "run", "--quiet", "--release", "--locked", "--bin", "pq_fuzz_tool", "--", "replay"]
    for target in ("pq_script", "pq_spend", "pq_address", "pq_wallet"):
        inputs = "seeds/" + target
        count = sum(path.is_file() for path in (FUZZ / inputs).iterdir())
        result = run([*command, target, inputs], cwd=FUZZ, env=env, capture=True)
        if not count or not re.search(rf"^{count} inputs passed", result.stdout, re.M):
            raise ValueError(f"incomplete replay for {target}")
        if target == "pq_wallet":
            check_wallet_paths(result.stdout)
        print(result.stdout)
    for plant in ("digest_drop_spent_coins", "digest_drop_sequence"):
        try:
            print(f"Control PQ_FUZZ_PLANT={plant}")
            run([*command, "pq_spend", "seeds/pq_spend"], cwd=FUZZ,
                env=dict(env, PQ_FUZZ_PLANT=plant), capture=True)
        except subprocess.CalledProcessError as error:
            if "panicked" not in error.stderr or not re.search(
                r"(digest: input|verdict: input|reference digest of input)", error.stderr
            ):
                raise
            print(f"Detected reference disagreement for {plant}")
        else:
            raise ValueError(f"undetected control {plant}")


def verify():
    print(f"{verify_file()} signed vectors verified independently")
    run([sys.executable, "-m", "unittest", "discover", "-s", "scripts/tests", "-p", "test_zip248*.py"])
    run(["cargo", "test", *CARGO, "--test", "pq_conformance"])
    run(["cargo", "test", *CARGO, "--lib", "pq"])
    run(["cargo", "test", "--locked", "-p", "zakura-address", "--lib", "pq"])
    replay()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("verify")
    bench = commands.add_parser("bench")
    bench.add_argument("--profile", choices=("smoke", "full"), default="full")
    bench.add_argument("--component", choices=pq_bench.COMPONENTS, default="all")
    report = commands.add_parser("report")
    report.add_argument("--results", required=True, type=Path)
    args = parser.parse_args()
    if args.command == "bench":
        pq_bench.collect(args, ROOT, CARGO, run)
    elif args.command == "report":
        pq_bench.report(args.results)
    if args.command == "verify":
        verify()


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        if error.stderr:
            print(error.stderr, file=sys.stderr)
        sys.exit(str(error))
