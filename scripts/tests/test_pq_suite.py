"""Tests of the script that judges the PQ shielded suite."""

import importlib.util
import json
import os
import sys
import tempfile
import unittest
from argparse import Namespace
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from unittest.mock import patch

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


class Replay(unittest.TestCase):
    def test_only_explicit_replays_select_an_individual_input(self):
        inherited = {"PQ_MODEL_REPLAY": "00", "PQ_MODEL_HISTORY_REPLAY": "01"}
        campaign = Namespace(seed=33, minutes=0, cases=1_000_000, histories=2_000)
        with patch.dict(os.environ, inherited), patch.object(pq_suite.subprocess, "run") as run:
            run.return_value.returncode = 0
            with redirect_stdout(StringIO()):
                pq_suite.check(Namespace())
                pq_suite.campaign(campaign)
                pq_suite.replay(Namespace(what="33"))
                for name in inherited:
                    pq_suite.replay(Namespace(what=f"{name}=abcd"))
            environments = [call.kwargs["env"] for call in run.call_args_list]
            replays = [{k: env[k] for k in inherited if k in env} for env in environments]
            self.assertEqual(replays[:3], [{}, {}, {}])
            self.assertEqual(replays[3:], [{name: "abcd"} for name in inherited])
            self.assertEqual(environments[1]["PQ_MODEL_CASES"], "1000000")
            self.assertEqual(environments[1]["PQ_MODEL_HISTORIES"], "2000")
            self.assertEqual(environments[2]["PQ_MODEL_SEED"], "33")
            for name, value in inherited.items():
                self.assertEqual(os.environ[name], value)


class Score(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.directory = Path(directory.name)
        self.reports = {
            "transaction-mistakes": ["any_branch"],
            "history-mistakes": ["any_anchor"],
            "comparisons": [{"Refused": "Amount"}],
            "events": [{"Switch": {"joinsplits": 2, "orchard": 1}}, "OlderAnchor"],
        }
        self.score = {
            "mistakes": ["any_anchor", "any_branch"],
            "comparisons": self.reports["comparisons"],
            "events": self.reports["events"],
        }

    def write_reports(self, directory):
        for group, items in self.reports.items():
            (directory / f"{group}.json").write_text(json.dumps(items))

    def test_score_uses_fresh_reports_even_with_a_replay_in_the_environment(self):
        def run(*args, env, **kwargs):
            self.assertTrue(pq_suite.REPLAYS.keys().isdisjoint(env))
            directory = Path(env["PQ_MODEL_REPORT_DIR"])
            self.assertFalse(any(directory.iterdir()))
            self.write_reports(directory)
            return Namespace(returncode=0)

        save = self.directory / "score.json"
        with patch.dict(os.environ, {name: "00" for name in pq_suite.REPLAYS}):
            with patch.object(pq_suite.subprocess, "run", run), redirect_stdout(StringIO()):
                self.assertEqual(pq_suite.score(Namespace(mutants=None, against=None, save=save)), 0)
        self.assertEqual(json.loads(save.read_text()), self.score)

    def test_failed_or_incomplete_run_cannot_overwrite_a_score(self):
        save = self.directory / "score.json"
        save.write_text("unchanged")
        args = Namespace(mutants=None, against=None, save=save)
        with patch.object(pq_suite, "run_tests", return_value=1), redirect_stdout(StringIO()):
            self.assertEqual(pq_suite.score(args), 1)
        with patch.object(pq_suite, "run_tests", return_value=0):
            with self.assertRaisesRegex(pq_suite.SuiteError, "transaction-mistakes.json"):
                pq_suite.score(args)
        self.assertEqual(save.read_text(), "unchanged")

    def test_rejects_invalid_or_duplicate_reports(self):
        self.write_reports(self.directory)
        for contents in ("{", "[]", "[null]", '["Changed", "Changed"]'):
            with self.subTest(contents=contents), self.assertRaises(pq_suite.SuiteError):
                (self.directory / "events.json").write_text(contents)
                pq_suite.read_score(self.directory)

    def test_rejects_count_only_baselines(self):
        with self.assertRaisesRegex(pq_suite.SuiteError, "regenerate"):
            pq_suite.losses(self.score, {**self.score, "comparisons": 1})

    def test_object_key_order_does_not_change_an_event(self):
        events = ["OlderAnchor", {"Switch": {"orchard": 1, "joinsplits": 2}}]
        self.assertEqual(pq_suite.losses({**self.score, "events": events}, self.score), [])

    def test_every_loss_counts_even_beside_a_gain(self):
        old = {**self.score, "survivors": ["x"]}
        better = {**old, "mistakes": [*old["mistakes"], "more"], "survivors": []}
        self.assertEqual(pq_suite.losses(better, old), [])
        worse = {
            "mistakes": ["any_anchor", "more"],
            "comparisons": [{"Refused": "Shape"}, "LastExpiry"],
            "events": ["OlderAnchor", {"Switch": {"joinsplits": 1, "orchard": 1}}],
            "survivors": ["x", "y"],
        }
        lost = [
            "mistake any_branch",
            'comparison {"Refused": "Amount"}',
            'event {"Switch": {"joinsplits": 2, "orchard": 1}}',
            "mutant y",
        ]
        self.assertEqual(pq_suite.losses(worse, old), lost)

    def test_a_score_without_mutants_cannot_replace_one_with_them(self):
        with self.assertRaises(pq_suite.SuiteError):
            pq_suite.losses(self.score, {**self.score, "survivors": []})


class Guard(unittest.TestCase):
    RULES = "tests/pq-model/src/reference/rules.rs"
    GENERATOR = "tests/pq-model/src/cases/mod.rs"

    def test_refuses_generators_together_with_what_judges_them(self):
        for paths, refused in [
            ([self.RULES, self.GENERATOR], True),
            ([self.RULES, "tests/pq-model/src/history/generators/attacks.rs"], True),
            ([pq_suite.ACCEPTED, self.GENERATOR], True),
            ([self.RULES, "tests/pq-model/src/production/mod.rs"], False),
            ([self.GENERATOR, "tests/pq-model/src/lib.rs"], True),
            ([self.GENERATOR, "tests/pq-model/src/history/wallet/mod.rs"], True),
            ([self.GENERATOR, "tests/pq-model/src/history/runner.rs"], True),
            (["tests/pq-model/src/history/generators/payments.rs", "tests/pq-model/src/history/mod.rs"], True),
            ([self.GENERATOR], False),
            (["tests/pq-model/src/history/generators/payments.rs"], False),
        ]:
            with self.subTest(paths=paths):
                self.assertEqual(bool(pq_suite.objections(paths, set(), set())), refused)

    def test_only_pure_generators_are_exempt_from_model_review(self):
        self.assertFalse(pq_suite.needs_review(self.GENERATOR))
        self.assertFalse(pq_suite.needs_review("tests/pq-model/src/history/generators/attacks.rs"))
        for path in (
            "lib.rs",
            "history/mod.rs",
            "history/runner.rs",
            "history/wallet/build.rs",
            "history/start.rs",
            "history/coverage.rs",
            "cases/bundle_shapes.rs",
            "history/new_checks.rs",
        ):
            with self.subTest(path=path):
                self.assertTrue(pq_suite.needs_review(f"tests/pq-model/src/{path}"))

    def test_refuses_to_lose_a_mistake(self):
        self.assertTrue(pq_suite.objections([], {"a", "b"}, {"b", "c"}))
        self.assertFalse(pq_suite.objections([], {"a"}, {"a", "b"}))

    def test_knows_the_files_and_the_mistakes(self):
        for place in pq_suite.FROZEN + pq_suite.GENERATORS:
            with self.subTest(place=place):
                self.assertTrue((pq_suite.ROOT / place).exists())
        for path in pq_suite.MISTAKES:
            with self.subTest(path=path):
                source = (pq_suite.ROOT / path).read_text()
                self.assertGreater(source.count('",\n'), 0)
                self.assertEqual(len(pq_suite.mistakes_in(source)), source.count('",\n'))


if __name__ == "__main__":
    unittest.main()
