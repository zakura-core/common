"""Public claims must match both the frozen examples and the fresh run."""
import copy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from pq_pages import CORPUS, TITLES, render
from zip248.properties import SUITES, property_report, test_name


def sample_runs():
    runs = {}
    for suite, (_, keys) in SUITES.items():
        sample = [
            {"id": key, "claim": f"Claim <{key}>", "example": "A & B",
             "line": 42, "expected": "3", "observed": "3"}
            for key in keys
        ]
        runs[suite] = {
            "test": test_name(suite), "seed": None if suite == "input_count_width" else 0,
            "cases": 2, "samples": [sample, copy.deepcopy(sample)],
        }
    return runs


class PropertyReport(unittest.TestCase):
    def setUp(self):
        self.runs = sample_runs()
        self.samples = self.runs["payment"]["samples"]

    def report(self):
        return property_report(self.runs, "src", "draft")

    def test_uses_test_claims_and_only_counts_applicable_samples(self):
        self.samples[0][0] = {"id": "swap", "skipped": "Equal amounts"}
        page = self.report()
        self.assertIn("Claim &lt;swap&gt;", page)
        self.assertIn("A &amp; B", page)
        self.assertIn("1 passed · 1 skipped", page)
        self.assertIn("Equal amounts", page)
        self.assertIn("Expected <code>3</code> · Observed <code>3</code>", page)
        self.assertIn("/lifecycle.rs#L42", page)
        self.assertIn("--seed 0 --cases 2 --property " + test_name("payment"), page)
        self.assertIn(test_name("input_count_width") + " -- --exact", page)

    def test_requires_all_suites(self):
        del self.runs["capacity"]
        with self.assertRaisesRegex(ValueError, "suite"):
            self.report()

    def test_rejects_a_truncated_run(self):
        self.samples.pop()
        with self.assertRaisesRegex(ValueError, "incomplete"):
            self.report()

    def test_rejects_a_duplicate_in_place_of_a_missing_check(self):
        self.samples[0][0] = self.samples[0][1]
        with self.assertRaisesRegex(ValueError, "duplicate"):
            self.report()

    def test_rejects_a_failed_comparison_even_after_a_pass(self):
        self.samples[1][0]["observed"] = "4"
        with self.assertRaisesRegex(ValueError, "failed swap"):
            self.report()

    def test_rejects_a_changed_claim(self):
        self.samples[1][0]["claim"] = "Different rule"
        with self.assertRaisesRegex(ValueError, "inconsistent"):
            self.report()

    def test_requires_evidence_for_each_claim(self):
        for sample in self.samples:
            sample[0] = {"id": "swap", "skipped": "Equal amounts"}
        with self.assertRaisesRegex(ValueError, "no applicable"):
            self.report()

    def test_only_the_conditional_check_can_skip(self):
        self.samples[0][1] = {"id": "requests", "skipped": "Missing"}
        with self.assertRaisesRegex(ValueError, "invalid skip"):
            self.report()


class PaymentReport(unittest.TestCase):
    def setUp(self):
        self.frozen = json.loads(CORPUS.read_text())
        self.observed = copy.deepcopy(self.frozen)

    def test_lists_each_payment_once(self):
        page = render(self.frozen, self.observed, "1" * 40, sample_runs())
        for case in TITLES:
            self.assertEqual(page.count(f'id="{case}"'), 1)
        self.assertIn("7,860 fewer bytes", page)
        self.assertIn("Signatures per PQ input in order <b>[2, 0]", page)
        self.assertIn("<b>8</b> generated cases", page)
        self.assertIn("<b>2</b> fixed boundary cases", page)
        self.assertIn("Claim &lt;swap&gt;", page)
        self.assertIn(self.frozen["vectors"][0]["txid"], page)

    def test_refuses_a_different_payment(self):
        self.observed["vectors"][0]["sent"] += 1
        with self.assertRaisesRegex(ValueError, "reproduce"):
            render(self.frozen, self.observed, "1" * 40, sample_runs())

    def test_comparison_requires_matching_spent_coins(self):
        shared = next(v for v in self.observed["vectors"] if v["case"] == "paired-shared")
        shared["pq"].reverse()
        with self.assertRaisesRegex(ValueError, "outpoint"):
            render(self.observed, self.observed, "1" * 40, sample_runs())
