#!/usr/bin/env python3
"""Run and judge the test suite of the PQ shielded transactions.

    pq_suite.py shards                print the two nightly job matrices as JSON
    pq_suite.py mutants OUTCOMES...   judge a full set of nightly mutation artifacts
"""

from __future__ import annotations

import argparse
import json
import sys
import tomllib
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path


ROOT = Path(__file__).resolve().parent.parent
ACCEPTED = "tests/pq-model/mutants-accepted.toml"


def matrix(prefix: str, count: int) -> dict:
    """Use the same shard indices for cargo-mutants and the uploaded report names."""
    jobs = [
        {"index": i, "shard": f"{i}/{count}", "artifact": f"{prefix}-{i}"}
        for i in range(count)
    ]
    return {"include": jobs}


MATRICES = {
    "transactions": matrix("mutants", 10),
    "verifiers": matrix("mutants-verifiers", 4),
}
SHARDS = {job["artifact"] for group in MATRICES.values() for job in group["include"]}


def shards(_: argparse.Namespace) -> int:
    print(json.dumps(MATRICES))
    return 0


class SuiteError(Exception):
    """The suite cannot be judged, or it got weaker."""


@dataclass
class MutantScore:
    """What became of the changes that cargo-mutants made to production."""

    caught: int = 0
    unviable: int = 0
    survivors: list[str] = field(default_factory=list)


def mutant_name(mutant: dict) -> str:
    """The name of a mutant without its place in the file, which any edit moves."""
    # cargo-mutants names it "FILE:LINE:COLUMN: CHANGE".
    file = mutant["file"]
    change = mutant["name"].removeprefix(file).split(": ", 1)[1]
    return f"{file}: {change}"


def read_outcomes(paths: list[Path]) -> MutantScore:
    """Require exactly one nonempty report from each nightly shard before scoring."""
    seen = set()
    for path in paths:
        name = path.parent.name
        if name not in SHARDS or path.name != "outcomes.json":
            raise SuiteError(f"unexpected mutation report: {path}")
        if name in seen:
            raise SuiteError(f"duplicate mutation report: {name}")
        seen.add(name)
    if missing := SHARDS - seen:
        raise SuiteError(f"missing mutation reports: {', '.join(sorted(missing))}")

    score = MutantScore()
    for path in paths:
        outcomes = json.loads(path.read_text())["outcomes"]
        if not any(outcome["scenario"] != "Baseline" for outcome in outcomes):
            raise SuiteError(f"{path}: no mutants tested")
        for outcome in outcomes:
            scenario, summary = outcome["scenario"], outcome["summary"]
            if scenario == "Baseline":
                if summary != "Success":
                    raise SuiteError(f"{path}: the tests fail without a mutant")
            elif summary == "CaughtMutant":
                score.caught += 1
            elif summary == "Timeout":
                raise SuiteError(f"{path}: timed out: {mutant_name(scenario['Mutant'])}")
            elif summary == "Unviable":
                score.unviable += 1
            elif summary == "MissedMutant":
                score.survivors.append(mutant_name(scenario["Mutant"]))
            else:
                raise SuiteError(f"{path}: unknown outcome {summary}")
    if score.caught == 0:
        raise SuiteError("no mutant was caught, so the run says nothing")
    return score


def read_accepted(path: Path) -> list[str]:
    entries = tomllib.loads(path.read_text()).get("accepted", [])
    for entry in entries:
        if not entry.get("mutant") or not entry.get("reason", "").strip():
            raise SuiteError(f"{path}: every entry needs a mutant and a reason")
    return [entry["mutant"] for entry in entries]


def judge_mutants(score: MutantScore, accepted: list[str]) -> tuple[list[str], list[str]]:
    """The survivors without a reason, and the reasons that no survivor needs."""
    survivors, reasons = Counter(score.survivors), Counter(accepted)
    return (
        sorted((survivors - reasons).elements()),
        sorted((reasons - survivors).elements()),
    )


def mutants(arguments: argparse.Namespace) -> int:
    score = read_outcomes(arguments.outcomes)
    unexplained, stale = judge_mutants(score, read_accepted(ROOT / ACCEPTED))
    print(
        f"{score.caught} mutants caught,"
        f" {len(score.survivors)} survived, {score.unviable} did not compile"
    )
    for name in unexplained:
        print(f"survived: {name}")
    for name in stale:
        print(f"no longer survives, remove its reason: {name}")
    return 1 if unexplained or stale else 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    commands = parser.add_subparsers(dest="command", required=True)
    command = commands.add_parser("shards", help="print the nightly job matrices")
    command.set_defaults(run=shards)

    command = commands.add_parser("mutants", help="judge the outcomes of cargo-mutants")
    command.add_argument("outcomes", nargs="+", type=Path)
    command.set_defaults(run=mutants)
    arguments = parser.parse_args()
    try:
        return arguments.run(arguments)
    except SuiteError as error:
        print(f"error: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
