#!/usr/bin/env python3
"""Run and judge the test suite of the PQ shielded transactions.

    pq_suite.py check                    the tests, on the same cases every time
    pq_suite.py campaign --minutes 30    the tests, on new random cases until the time is up
    pq_suite.py replay WHAT              one failure again: a seed, or the NAME=HEX it printed
    pq_suite.py score [--save FILE] [--against FILE] [--mutants OUTCOMES...]
                                         what the suite notices, and whether that got worse
    pq_suite.py guard [--base REF]       whether a change may weaken the suite
    pq_suite.py shards                   print the two nightly job matrices as JSON
    pq_suite.py mutants OUTCOMES...      judge a full set of nightly mutation artifacts

.claude/skills/pq-suite says how an agent works with them.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import secrets
import subprocess
import sys
import tempfile
import time
import tomllib
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path


ROOT = Path(__file__).resolve().parent.parent
MODEL = "tests/pq-model"
ACCEPTED = f"{MODEL}/mutants-accepted.toml"
# The deliberate mistakes in the rules of a transaction, and in those of a chain.
MISTAKES = (f"{MODEL}/src/mutations/mod.rs", f"{MODEL}/src/history/mutations.rs")
TESTS = ("cargo", "test", "--locked", "--release", "-p", "zakura-pq-model", "--tests", "--")
# The variables that replay one case or one history, and the test that reads each.
REPLAYS = {
    "PQ_MODEL_REPLAY": "every_combination_agrees",
    "PQ_MODEL_HISTORY_REPLAY": "every_history_keeps_the_invariants",
}
# Protect new model files by default. Bundle shapes also classify observed transactions.
FROZEN = (
    f"{MODEL}/",
    ".cargo/mutants.toml",
    ".cargo/mutants-verifiers.toml",
    ".github/workflows/pq-nightly.yml",
    "scripts/pq_suite.py",
    "scripts/tests/test_pq_suite.py",
)
GENERATORS = (
    f"{MODEL}/src/cases/mod.rs",
    f"{MODEL}/src/cases/input_changes.rs",
    f"{MODEL}/src/history/generators/",
)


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


def test_environment(**variables: str) -> dict[str, str]:
    """A replay skips random generation and coverage checks. Only an explicit replay may do so."""
    environment = os.environ.copy()
    for name in (*REPLAYS, "PQ_MODEL_REPORT_DIR"):
        environment.pop(name, None)
    environment.update(variables)
    return environment


def run_tests(*arguments: str, **variables: str) -> int:
    """Runs the tests of the model, which print what failed and what replays it."""
    environment = test_environment(**variables)
    return subprocess.run([*TESTS, *arguments], cwd=ROOT, env=environment).returncode


def check(_: argparse.Namespace) -> int:
    return run_tests()


def campaign(arguments: argparse.Namespace) -> int:
    end = time.monotonic() + 60 * arguments.minutes
    seed = secrets.randbits(63) if arguments.seed is None else arguments.seed
    runs = 0
    while runs == 0 or time.monotonic() < end:
        # A failure stops the campaign, since every later seed would find it again.
        print(f"seed {seed}", flush=True)
        sizes = {
            "PQ_MODEL_CASES": str(arguments.cases),
            "PQ_MODEL_HISTORIES": str(arguments.histories),
        }
        if run_tests("--skip", "mutation", PQ_MODEL_SEED=str(seed), **sizes) != 0:
            settings = " ".join(f"{name}={value}" for name, value in sizes.items())
            print(f"failed. This run again: {settings} scripts/pq_suite.py replay {seed}")
            return 1
        runs += 1
        seed = (seed + 1) % 2**64
    print(f"{runs} seeds passed, the last one {(seed - 1) % 2**64}")
    return 0


def replay(arguments: argparse.Namespace) -> int:
    name, separator, value = arguments.what.partition("=")
    if separator and name in REPLAYS:
        return run_tests("--exact", REPLAYS[name], "--nocapture", **{name: value})
    if name.isdecimal() and not separator:
        return run_tests("--skip", "mutation", PQ_MODEL_SEED=name)
    raise SuiteError(f"neither a seed nor one of {', '.join(REPLAYS)}: {name}")


def mistakes_in(source: str) -> set[str]:
    """Check for deleted mistakes before building either revision in guard."""
    return set(re.findall(r'^\s+\w+ = "(\w+)",$', source, re.MULTILINE))


def read_json(path: Path):
    try:
        return json.loads(path.read_text())
    except (OSError, ValueError) as error:
        raise SuiteError(f"cannot read {path.name}: {error}") from error


def identities(group: str, entries: list) -> set[str]:
    """Include every field of a requirement, regardless of JSON object key order."""
    if not isinstance(entries, list) or not entries:
        raise SuiteError(f"expected a nonempty list of {group}, regenerate the score")
    names = set()
    for entry in entries:
        if isinstance(entry, str) and entry:
            name = entry
        elif group in ("comparisons", "events") and isinstance(entry, dict) and len(entry) == 1:
            name = json.dumps(entry, sort_keys=True)
        else:
            raise SuiteError(f"invalid entry in {group}: {entry!r}")
        if name in names:
            raise SuiteError(f"duplicate entry in {group}: {name}")
        names.add(name)
    return names


def read_score(directory: Path) -> dict:
    """Read only the four reports written by this successful test run."""
    mistakes = []
    for suite in ("transaction", "history"):
        group = f"{suite}-mistakes"
        mistakes.extend(identities(group, read_json(directory / f"{group}.json")))
    result = {
        "mistakes": sorted(mistakes),
        "comparisons": read_json(directory / "comparisons.json"),
        "events": read_json(directory / "events.json"),
    }
    for group, entries in result.items():
        identities(group, entries)
    return result


def losses(new: dict, old: dict) -> list[str]:
    """What the suite noticed and no longer does."""
    if not isinstance(old, dict):
        raise SuiteError("expected a saved score")
    lost = []
    for group, label in (("mistakes", "mistake"), ("comparisons", "comparison"), ("events", "event")):
        missing = identities(group, old.get(group)) - identities(group, new[group])
        lost.extend(f"{label} {name}" for name in sorted(missing))
    if "survivors" in old:
        if "survivors" not in new:
            raise SuiteError("the old score has mutants, so the new one needs --mutants")
        survivors = Counter(new["survivors"]) - Counter(old["survivors"])
        lost.extend(f"mutant {name}" for name in sorted(survivors.elements()))
    return lost


def score(arguments: argparse.Namespace) -> int:
    with tempfile.TemporaryDirectory() as directory:
        if run_tests(PQ_MODEL_REPORT_DIR=directory) != 0:
            print("the tests fail, so there is no score")
            return 1
        new = read_score(Path(directory))
    if arguments.mutants:
        new["survivors"] = sorted(read_outcomes(arguments.mutants).survivors)
    print(
        f"{len(new['mistakes'])} mistakes caught, {len(new['comparisons'])} comparisons and"
        f" {len(new['events'])} events reached"
        + (f", {len(new['survivors'])} mutants survived" if "survivors" in new else "")
    )
    lost = losses(new, read_json(arguments.against)) if arguments.against else []
    for name in lost:
        print(f"lost: {name}")
    if arguments.save and not lost:
        arguments.save.write_text(json.dumps(new, indent=2) + "\n")
    return 1 if lost else 0


def within(path: str, places: tuple[str, ...]) -> bool:
    return any(path == place or place.endswith("/") and path.startswith(place) for place in places)


def needs_review(path: str) -> bool:
    return within(path, FROZEN) and not within(path, GENERATORS)


def objections(changed: list[str], old: set[str], new: set[str]) -> list[str]:
    """Why a change might weaken the suite unseen."""
    found = []
    frozen = [path for path in changed if needs_review(path)]
    generators = [path for path in changed if within(path, GENERATORS)]
    if generators and frozen:
        found.append(
            "it changes the generators together with what judges them, so split it: "
            + ", ".join(frozen + generators)
        )
    found.extend(f"it removes the mistake {name}" for name in sorted(old - new))
    return found


def git(*arguments: str) -> str:
    ran = subprocess.run(["git", *arguments], cwd=ROOT, capture_output=True, text=True)
    if ran.returncode != 0:
        raise SuiteError(f"git {arguments[0]}: {ran.stderr.strip()}")
    return ran.stdout


def guard(arguments: argparse.Namespace) -> int:
    base = git("merge-base", arguments.base, "HEAD").strip()
    # Only what the base has can get weaker. The working tree counts, committed or not.
    before = git("ls-tree", "--name-only", base, "--", *MISTAKES).splitlines()
    if not before:
        print("the base has no suite to weaken")
        return 0
    changed = git("diff", "--name-only", "--no-renames", base).splitlines()
    changed += git("ls-files", "--others", "--exclude-standard").splitlines()
    after = [path for path in MISTAKES if (ROOT / path).exists()]
    old = set().union(*(mistakes_in(git("show", f"{base}:{path}")) for path in before))
    new = set().union(*(mistakes_in((ROOT / path).read_text()) for path in after))
    found = objections(changed, old, new)
    for objection in found:
        print(f"refused: {objection}")
    if not found and (frozen := [path for path in changed if needs_review(path)]):
        print(f"a person must approve the change to {', '.join(frozen)}")
    return 1 if found else 0


def main() -> int:
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    commands = parser.add_subparsers(dest="command", required=True)

    command = commands.add_parser("check", help="run the tests")
    command.set_defaults(run=check)

    command = commands.add_parser("campaign", help="run the tests on new random cases")
    command.add_argument("--minutes", type=float, default=30)
    command.add_argument("--seed", type=int, help="the first seed (default: a random one)")
    command.add_argument("--cases", type=int, default=1_000_000, help="for each seed")
    command.add_argument("--histories", type=int, default=2_000, help="for each seed")
    command.set_defaults(run=campaign)

    command = commands.add_parser("replay", help="run one failure again")
    command.add_argument("what", help="a seed, or the NAME=HEX that a failure printed")
    command.set_defaults(run=replay)

    command = commands.add_parser("score", help="say what the suite notices")
    command.add_argument("--save", type=Path, help="write the score, unless it got worse")
    command.add_argument("--against", type=Path, help="fail if a requirement was lost")
    command.add_argument("--mutants", nargs="+", type=Path, help="outcomes of cargo-mutants")
    command.set_defaults(run=score)

    command = commands.add_parser("guard", help="refuse a change that may weaken the suite")
    command.add_argument("--base", default="origin/main")
    command.set_defaults(run=guard)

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
