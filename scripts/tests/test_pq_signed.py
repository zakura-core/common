"""Replay portable signed examples without linking Common."""
import json
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from zip248 import pq_signed


class SignedTransactions(unittest.TestCase):
    def test_portable_corpus(self):
        self.assertGreater(pq_signed.verify_file(), 0)

    def test_independent_expectations(self):
        for field in ("digest", "commitment"):
            with self.subTest(field=field):
                vector = json.loads(pq_signed.CORPUS.read_text())["vectors"][0]
                vector["pq"][0][field] = "00" * 32
                with self.assertRaisesRegex(ValueError, field):
                    pq_signed.verify(vector)
