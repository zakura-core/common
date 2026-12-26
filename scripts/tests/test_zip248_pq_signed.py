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

    def test_case_names_require_the_expected_spend(self):
        vectors = json.loads(pq_signed.CORPUS.read_text())["vectors"]
        for vector in vectors:
            for other in vectors:
                if vector["case"] != other["case"]:
                    with self.subTest(original=vector["case"], label=other["case"]):
                        with self.assertRaisesRegex(ValueError, "case"):
                            pq_signed.verify(dict(vector, case=other["case"]))

    def test_threshold_requires_three_distinct_bonsai_keys(self):
        vectors = json.loads(pq_signed.CORPUS.read_text())["vectors"]
        threshold = next(v for v in vectors if v["case"] == "threshold")
        for key in (threshold["keys"][0], "00" * 39):
            with self.subTest(key_bytes=len(key) // 2):
                threshold["keys"][1] = key
                with self.assertRaisesRegex(ValueError, "distinct Bonsai keys"):
                    pq_signed.verify(threshold)

    def test_mixed_fee_uses_the_final_legacy_script(self):
        vectors = json.loads(pq_signed.CORPUS.read_text())["vectors"]
        mixed = next(v for v in vectors if v["case"] == "mixed")
        # A 199-byte legacy input and 15,806 PQ bytes need 22 actions, not 21.
        mixed["legacy"][0]["script_sig"] = "00" * 156
        with self.assertRaisesRegex(ValueError, "ZIP 317 fee"):
            pq_signed.verify(mixed)

    def test_fee_rounds_the_combined_input_weight_once(self):
        # ZIP 317 revision 3 example. The encoded inputs occupy 179 and 1,505 bytes.
        self.assertEqual(pq_signed.fee_actions([bytes(136)], [bytes(1460)], 42), 3)
        self.assertEqual(pq_signed.fee_actions([bytes(136)], [bytes(1461)], 42), 4)
        self.assertEqual(pq_signed.fee_actions([bytes(106)] * 12, [bytes(7858)] * 2, 42), 31)

    def test_output_size_and_grace_actions_set_the_minimum_fee(self):
        self.assertEqual(pq_signed.fee_actions([], [], 34), 2)
        self.assertEqual(pq_signed.fee_actions([], [], 68), 2)
        self.assertEqual(pq_signed.fee_actions([], [], 69), 3)

    def test_later_shared_inputs_have_legacy_weight(self):
        # The first input contributes 7,903 bytes. The empty second script
        # still contributes 43 bytes, weighted five times under shared signing.
        scripts = [bytes(7858), b""]
        self.assertEqual(pq_signed.fee_actions([], scripts, 42, shared=True), 11)

    def test_five_shared_inputs_stay_within_eleven_actions(self):
        # Four later inputs contribute 4 * 43 * 5 bytes. A weight of six
        # would push the total above 8,800 bytes and charge a twelfth action.
        scripts = [bytes(7858)] + [b""] * 4
        self.assertEqual(pq_signed.fee_actions([], scripts, 42, shared=True), 11)
