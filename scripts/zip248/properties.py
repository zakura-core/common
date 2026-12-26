"""Collect and validate evidence emitted by the generated Rust tests."""
from html import escape
import json
import os
from pathlib import Path
import subprocess
import tempfile

from pq_eval import CARGO, ROOT
from zip248.pq_signed import check

PREFIX = "transaction::v7::tests::builder::pq_pczt::shared::generated::"
SOURCE = "crates/zcash_primitives/src/transaction/v7/tests/builder/pq_pczt/shared/generated"
# This inventory prevents a deleted test or assertion from silently reducing coverage.
# Claim text, observations and sample counts come from the tests themselves.
SUITES = {
    "payment": ("Signing a payment", (
        "swap", "requests", "message", "verify", "txid", "authorization", "size", "fee",
    )),
    "eligibility": ("When sharing is available", ("eligibility",)),
    "signing_sequence": ("Collecting signer replies", ("duplicate", "single", "threshold")),
    "capacity": ("Fitting a payment into a byte budget", ("fit", "under")),
    "input_count_width": ("Encoding 252 and 253 inputs", ("size", "fee")),
}


RELATED_RULES = {
    "payment": "L205-L284",
    "eligibility": "L205-L268",
    "signing_sequence": "L274-L284",
    "capacity": "L205-L219",
    "input_count_width": "L446-L470",
}


def test_name(suite):
    return PREFIX + ("lifecycle::" if suite == "signing_sequence" else "") + suite


def collect():
    with tempfile.TemporaryDirectory() as folder:
        env = dict(os.environ, PQ_PROPERTY_DIR=folder, PQ_TEST_SEED="0")
        env.pop("PQ_TEST_CASES", None)
        subprocess.run(
            ["cargo", "test", *CARGO, "--lib", PREFIX], cwd=ROOT, env=env, check=True,
        )
        return {path.stem: json.loads(path.read_text()) for path in sorted(Path(folder).glob("*.json"))}


def group_checks(suite, run):
    """Validate each sample before counting it. A conditional skip has no observed value."""
    check(run["test"] == test_name(suite), f"wrong test for {suite}")
    fixed = suite == "input_count_width"
    check(run["seed"] == (None if fixed else 0), f"wrong seed for {suite}")
    cases = run["cases"]
    check(type(cases) is int and cases > 0 and cases == len(run["samples"]), f"incomplete {suite}")
    if fixed:
        check(cases == 2, "missing input count boundary")
    groups = {key: [] for key in SUITES[suite][1]}
    for sample in run["samples"]:
        ids = [row["id"] for row in sample]
        check(len(ids) == len(groups) and set(ids) == groups.keys(), f"missing or duplicate check in {suite}")
        for row in sample:
            key = row["id"]
            if "skipped" in row:
                check(key == "swap" and set(row) == {"id", "skipped"} and row["skipped"], "invalid skip")
            else:
                check(all(isinstance(row[field], str) and row[field].strip()
                          for field in ("claim", "example", "expected", "observed")), f"incomplete {key}")
                check(type(row["line"]) is int and row["line"] > 0, f"invalid source for {key}")
            groups[key].append(row)
    return groups


def property_row(key, rows, source):
    applicable = [row for row in rows if "skipped" not in row]
    check(applicable, f"no applicable cases for {key}")
    failed = sum(row["expected"] != row["observed"] for row in applicable)
    check(failed == 0, f"failed {key}")
    passed = len(applicable) - failed
    example = applicable[0]
    check(all(r["claim"] == example["claim"] and r["line"] == example["line"] for r in applicable),
          f"inconsistent definition for {key}")
    skipped = len(rows) - len(applicable)
    reasons = " ".join(sorted({r["skipped"] for r in rows if "skipped" in r}))
    score = f"{passed} passed" + (f" · {skipped} skipped" if skipped else "")
    return f"""<details class="property" {'open' if key == 'swap' else ''}>
    <summary><span>{escape(example['claim'])}</span>
    <b>{score}</b></summary>
    <div class="evidence">
    <p>{len(rows)} total · {len(applicable)} applicable · {passed} passed · {failed} failed · {skipped} skipped
    {escape(reasons)}</p>
    <strong>Example from this run</strong>
    <div>{escape(example['example'])}</div>
    <p>Expected <code>{escape(example['expected'])}</code> · Observed <code>{escape(example['observed'])}</code></p>
    <a href="{source}#L{example['line']}">Inspect this assertion in Rust</a>
    </div></details>"""


def property_report(runs, source, draft):
    check(runs.keys() == SUITES.keys(), "missing or unexpected property suite")
    sections = []
    for suite, (title, _) in SUITES.items():
        run = runs[suite]
        groups = group_checks(suite, run)
        path = SOURCE + ("/lifecycle.rs" if suite == "signing_sequence" else ".rs")
        cards = "".join(property_row(key, rows, f"{source}/{path}") for key, rows in groups.items())
        if run["seed"] is None:
            label = "Fixed boundaries"
            replay = f"cargo test {' '.join(CARGO)} --lib {run['test']} -- --exact"
        else:
            label = f"Seed {run['seed']}"
            replay = (f"python3 scripts/pq_eval.py explore --seed {run['seed']} "
                      f"--cases {run['cases']} --property {run['test']}")
        samples = "1 sample" if run["cases"] == 1 else f"{run['cases']} samples"
        sections.append(f"""<section id="checks-{suite}">
            <h3>{title}</h3><small>{label} · {samples} · <a href="{draft}#{RELATED_RULES[suite]}">Related draft rules</a></small>
            {cards}
            <details class="replay"><summary>Reproduce this group</summary>
            <code>{escape(replay)}</code></details>
        </section>""")
    return "".join(sections)
