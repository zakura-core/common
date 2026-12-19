#!/usr/bin/env python3
"""Verify frozen PQ examples or explore generated shared payments with a fixed seed."""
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


def explore(seed, cases, property_name=None):
    if not 0 <= seed < 2**64 or not 1 <= cases < 2**32:
        raise ValueError("seed must fit u64 and cases must be a positive u32")
    prefix = "pq_pczt::shared::generated::"
    if property_name and prefix not in property_name:
        raise ValueError("use the full generated test name from the replay command")
    env = dict(os.environ, PQ_TEST_SEED=str(seed), PQ_TEST_CASES=str(cases))
    command = ["cargo", "test", *CARGO, "--lib", property_name or prefix, "--", "--show-output"]
    if property_name:
        command.append("--exact")
    result = run(command, env=env, capture=True)
    print(result.stdout)
    if not re.search(rf": {cases} cases passed with seed {seed}$", result.stdout, re.M):
        raise ValueError("no generated property completed the requested cases")


def verify():
    print(f"{verify_file()} signed vectors verified independently")
    run([sys.executable, "-m", "unittest", "discover", "-s", "scripts/tests", "-p", "test_zip248*.py"])
    run(["cargo", "test", *CARGO, "--test", "pq_conformance"])
    env = os.environ.copy()
    env.pop("PQ_TEST_SEED", None)
    env.pop("PQ_TEST_CASES", None)
    run(["cargo", "test", *CARGO, "--lib", "pq"], env=env)
    run(["cargo", "test", "--locked", "-p", "zakura-address", "--lib", "pq"])
    replay()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("verify")
    generated = commands.add_parser("explore", help="run generated shared payments")
    generated.add_argument("--seed", required=True, type=int)
    generated.add_argument("--cases", required=True, type=int, help="examples per property")
    generated.add_argument("--property", help="replay one generated test by full name")
    bench = commands.add_parser("bench")
    bench.add_argument("--profile", choices=("smoke", "full"), default="full")
    bench.add_argument("--component", choices=pq_bench.COMPONENTS, default="all")
    report = commands.add_parser("report")
    report.add_argument("--results", required=True, type=Path)
    args = parser.parse_args()
    if args.command == "explore":
        explore(args.seed, args.cases, args.property)
    elif args.command == "bench":
        pq_bench.collect(args, ROOT, CARGO, run)
    elif args.command == "report":
        pq_bench.report(args.results)
    if args.command == "verify":
        verify()


if __name__ == "__main__":
    try:
        main()
    except ValueError as error:
        sys.exit(str(error))
    except subprocess.CalledProcessError as error:
        if error.stdout:
            print(error.stdout, file=sys.stderr)
        if error.stderr:
            print(error.stderr, file=sys.stderr)
        sys.exit(str(error))
