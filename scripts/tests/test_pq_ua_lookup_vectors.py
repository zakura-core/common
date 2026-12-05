"""Checks that `pq_ua_lookup_vectors.json` is what its generator writes today, so an edit
to either one alone fails, and checks the properties the shared vectors promise."""

import contextlib
import importlib.util
import io
import json
import sys
import unittest
from pathlib import Path


ROOT = Path(__file__).parents[2]
SCRIPT = ROOT / "scripts" / "generate_pq_ua_lookup_vectors.py"
VECTORS = ROOT / "crates/zcash_address/src/kind/unified/pq_ua_lookup_vectors.json"
SPEC = importlib.util.spec_from_file_location("generate_pq_ua_lookup_vectors", SCRIPT)
assert SPEC and SPEC.loader
generator = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = generator
SPEC.loader.exec_module(generator)


class PqUaLookupVectorsTest(unittest.TestCase):
    def setUp(self):
        self.text = VECTORS.read_text()
        self.document = json.loads(self.text)

    def test_generator_self_test_passes(self):
        with contextlib.redirect_stdout(io.StringIO()):
            generator.self_test()

    def test_file_matches_the_generator(self):
        self.assertEqual(generator.render(), self.text)

    def test_eligible_cases_name_one_key(self):
        for case in self.document["cases"]:
            with self.subTest(case=(case["name"], case["network"])):
                if not case["lookup_eligible"]:
                    self.assertNotIn("canonical", case)
                    continue
                self.assertTrue(case["ua_valid"])
                self.assertEqual((case["format"], case["scheme"]), (0, 1))
                self.assertEqual(len(bytes.fromhex(case["commitment_hex"])), 32)
                hrp = generator.HRP_TU[case["network"]]
                self.assertEqual(
                    case["canonical"],
                    generator.encode_ua(
                        hrp,
                        [
                            generator.item(
                                generator.PQ_BONSAI,
                                bytes.fromhex(case["commitment_hex"]),
                            )
                        ],
                    ),
                )

    def test_bare_lookup_string_is_canonical(self):
        for case in self.document["cases"]:
            if case["name"] in ("pq_only", "pq_zero_commitment"):
                with self.subTest(network=case["network"]):
                    self.assertEqual(case["address"], case["canonical"])

    def test_probes_are_the_zero_commitment_cases(self):
        zero = {
            case["network"]: case["address"]
            for case in self.document["cases"]
            if case["name"] == "pq_zero_commitment"
        }
        self.assertEqual(self.document["probe"], zero)


if __name__ == "__main__":
    unittest.main()
