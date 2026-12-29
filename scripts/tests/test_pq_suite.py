"""Tests of the script that judges the PQ shielded suite."""

import importlib.util
import json
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "pq_suite.py"
SPEC = importlib.util.spec_from_file_location("pq_suite", SCRIPT)
pq_suite = importlib.util.module_from_spec(SPEC)
sys.modules["pq_suite"] = pq_suite
SPEC.loader.exec_module(pq_suite)


def outcome(summary, line=1, change="replace > with >= in fee"):
    file = "src/fees.rs"
    name = f"{file}:{line}:5: {change}"
    return {"scenario": {"Mutant": {"file": file, "name": name}}, "summary": summary}


BASELINE = {"scenario": "Baseline", "summary": "Success"}
SURVIVOR = "src/fees.rs: replace > with >= in fee"


class Mutants(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.directory = Path(directory.name)

    def reports(self, *shards):
        paths = []
        for index, name in enumerate(sorted(pq_suite.SHARDS)):
            outcomes = shards[index] if index < len(shards) else [outcome("CaughtMutant")]
            path = self.directory / name / "outcomes.json"
            path.parent.mkdir(exist_ok=True)
            path.write_text(json.dumps({"outcomes": outcomes}))
            paths.append(path)
        return paths

    def score(self, *shards):
        return pq_suite.read_outcomes(self.reports(*shards))

    def test_matrix_partitions_each_suite_and_uploads_unique_reports(self):
        names = []
        for suite in ("transactions", "verifiers"):
            jobs = pq_suite.MATRICES[suite]["include"]
            self.assertTrue(jobs)
            for index, job in enumerate(jobs):
                self.assertEqual(job["index"], index)
                self.assertEqual(job["shard"], f"{index}/{len(jobs)}")
                self.assertTrue(job["artifact"].startswith("mutants-"))
                names.append(job["artifact"])
        self.assertCountEqual(names, pq_suite.SHARDS)

    def test_adds_the_shards_up(self):
        score = self.score(
            [BASELINE, outcome("CaughtMutant"), outcome("MissedMutant")],
            [BASELINE, outcome("Unviable")],
        )
        self.assertEqual((score.caught, score.unviable), (len(pq_suite.SHARDS) - 1, 1))
        self.assertEqual(score.survivors, [SURVIVOR])

    def test_requires_each_transaction_and_verifier_report_exactly_once(self):
        paths = self.reports()
        for incomplete in (paths[1:], paths[:-1], paths[:1]):
            with self.assertRaisesRegex(pq_suite.SuiteError, "missing mutation reports"):
                pq_suite.read_outcomes(incomplete)
        with self.assertRaisesRegex(pq_suite.SuiteError, "duplicate"):
            pq_suite.read_outcomes(paths[:-1] + [paths[0]])
        with self.assertRaisesRegex(pq_suite.SuiteError, "unexpected"):
            pq_suite.read_outcomes(paths + [self.directory / "extra" / "outcomes.json"])

    def test_timeout_is_inconclusive_even_when_other_mutants_are_caught(self):
        with self.assertRaisesRegex(pq_suite.SuiteError, "timed out: src/fees.rs"):
            self.score([outcome("CaughtMutant"), outcome("Timeout")])

    def test_a_run_that_says_nothing_is_an_error(self):
        failed = {"scenario": "Baseline", "summary": "Failure"}
        for outcomes in ([], [BASELINE], [failed, outcome("CaughtMutant")], [outcome("New")]):
            with self.subTest(outcomes=outcomes), self.assertRaises(pq_suite.SuiteError):
                self.score(outcomes)
        with self.assertRaisesRegex(pq_suite.SuiteError, "no mutant was caught"):
            self.score(*[[outcome("Unviable")]] * len(pq_suite.SHARDS))

    def test_a_reason_holds_for_one_survivor_wherever_it_moves(self):
        score = self.score(
            [outcome("CaughtMutant"), outcome("MissedMutant", 7), outcome("MissedMutant", 90)]
        )
        self.assertEqual(pq_suite.judge_mutants(score, [SURVIVOR] * 2), ([], []))
        self.assertEqual(pq_suite.judge_mutants(score, [SURVIVOR]), ([SURVIVOR], []))
        self.assertEqual(pq_suite.judge_mutants(score, [SURVIVOR] * 3), ([], [SURVIVOR]))

    def test_every_accepted_survivor_has_a_reason(self):
        path = self.directory / "accepted.toml"
        path.write_text('[[accepted]]\nmutant = "a"\nreason = " "\n')
        with self.assertRaises(pq_suite.SuiteError):
            pq_suite.read_accepted(path)
        pq_suite.read_accepted(pq_suite.ROOT / pq_suite.ACCEPTED)


if __name__ == "__main__":
    unittest.main()
