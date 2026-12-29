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

    def score(self, *shards):
        paths = []
        for index, outcomes in enumerate(shards):
            path = self.directory / f"{index}.json"
            path.write_text(json.dumps({"outcomes": outcomes}))
            paths.append(path)
        return pq_suite.read_outcomes(paths)

    def test_adds_the_shards_up(self):
        score = self.score(
            [BASELINE, outcome("CaughtMutant"), outcome("MissedMutant")],
            [BASELINE, outcome("Timeout"), outcome("Unviable")],
        )
        self.assertEqual((score.caught, score.unviable), (1, 1))
        self.assertEqual(score.endless, [SURVIVOR])
        self.assertEqual(score.survivors, [SURVIVOR])

    def test_a_run_that_says_nothing_is_an_error(self):
        failed = {"scenario": "Baseline", "summary": "Failure"}
        endless = [BASELINE, outcome("Timeout")]
        for outcomes in ([BASELINE], endless, [failed, outcome("CaughtMutant")], [outcome("New")]):
            with self.subTest(outcomes=outcomes), self.assertRaises(pq_suite.SuiteError):
                self.score(outcomes)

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
