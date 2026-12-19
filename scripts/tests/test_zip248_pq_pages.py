"""Public claims must match both the frozen examples and the fresh run."""
import copy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from pq_pages import CORPUS, TITLES, render


class PaymentReport(unittest.TestCase):
    def setUp(self):
        self.frozen = json.loads(CORPUS.read_text())
        self.observed = copy.deepcopy(self.frozen)

    def test_lists_each_payment_once(self):
        page = render(self.frozen, self.observed, "1" * 40)
        for case in TITLES:
            self.assertEqual(page.count(f'id="{case}"'), 1)
        self.assertIn("7,860 fewer bytes", page)
        self.assertIn("Expected [2, 0], observed [2, 0]", page)
        self.assertIn(self.frozen["vectors"][0]["txid"], page)

    def test_refuses_a_different_payment(self):
        self.observed["vectors"][0]["sent"] += 1
        with self.assertRaisesRegex(ValueError, "reproduce"):
            render(self.frozen, self.observed, "1" * 40)

    def test_comparison_requires_matching_spent_coins(self):
        shared = next(v for v in self.observed["vectors"] if v["case"] == "paired-shared")
        shared["pq"].reverse()
        with self.assertRaisesRegex(ValueError, "outpoint"):
            render(self.observed, self.observed, "1" * 40)
