import contextlib
import importlib.util
import io
import sys
import unittest
from pathlib import Path


ROOT = Path(__file__).parents[2]
SCRIPT = ROOT / "scripts" / "zip248" / "oracle.py"
TESTS = ROOT / "crates" / "zcash_primitives" / "src" / "transaction" / "v7" / "tests"
VECTORS = TESTS / "vectors.rs"
ENVELOPE_VECTORS = TESTS / "envelope_vectors.rs"
SPEC = importlib.util.spec_from_file_location("zip248_oracle", SCRIPT)
assert SPEC and SPEC.loader
oracle = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = oracle
SPEC.loader.exec_module(oracle)


class FrozenVectorsTest(unittest.TestCase):
    def test_oracle_agrees_with_the_frozen_vectors(self):
        vectors = oracle.read_vectors(str(VECTORS))
        self.assertGreaterEqual(len(vectors), 5)
        checked = 0
        for vector in vectors:
            with self.subTest(txid=vector["txid"]):
                checked += oracle.check_vector(vector)
        self.assertGreater(checked, 0)

    def test_oracle_rejects_a_changed_digest(self):
        vector = oracle.read_vectors(str(VECTORS))[0]
        vector["txid"] = "00" * 32
        with self.assertRaises(AssertionError):
            oracle.check_vector(vector)

    def test_a_vector_has_a_group_of_transparent_inputs(self):
        labels = [label for vector in oracle.read_vectors(str(VECTORS))
                  for label, _ in vector["sigs"]]
        self.assertIn("g 0,2", labels)
        self.assertIn("t 1", labels)
        # Two interleaved groups, neither of which starts at the first input.
        self.assertIn("g 1,3,5", labels)
        self.assertIn("g 2,4", labels)

    def test_oracle_rejects_a_changed_group_digest(self):
        vector = next(v for v in oracle.read_vectors(str(VECTORS))
                      if any(label.startswith("g ") for label, _ in v["sigs"]))
        vector["sigs"] = [(label, "00" * 32 if label.startswith("g ") else digest)
                          for label, digest in vector["sigs"]]
        with self.assertRaises(AssertionError):
            oracle.check_vector(vector)

    def test_oracle_rejects_a_group_whose_inputs_break_a_rule(self):
        individual, first, covered = b"\x01\x00", b"\x03\x01\x00\x00", b"\x03\x01\x00\x00"
        script = b"\x51"
        valid = [(first, script), (individual, script), (covered, b"")]
        self.assertEqual(oracle.transparent_groups(valid, [7, 8, 7]), {0: [0, 2]})
        broken = {
            "names a later input": ([(b"\x03\x01\x01\x00", script), (covered, b"")], [7, 7]),
            "names an input that starts no group": ([(individual, script), (covered, b"")], [7, 7]),
            "a group of one input": ([(first, script), (individual, script)], [7, 7]),
            "a first input has no scriptSig": ([(first, b""), (covered, b"")], [7, 7]),
            "a covered input has a scriptSig": ([(first, script), (covered, script)], [7, 7]),
            "sequence numbers differ": ([(first, script), (covered, b"")], [7, 8]),
        }
        for rule, (auth, sequences) in broken.items():
            with self.subTest(rule=rule):
                with self.assertRaises(AssertionError) as raised:
                    oracle.transparent_groups(auth, sequences)
                self.assertEqual(raised.exception.args[0][0], rule)

    def test_oracle_agrees_with_the_envelope_vectors(self):
        vectors = oracle.envelope_vectors_from_rust(ENVELOPE_VECTORS.read_text())
        self.assertEqual(len(vectors), 6)
        for vector in vectors:
            with self.subTest(scenario=vector["scenario"]):
                oracle.check_envelope_vector(vector)

    def test_sighash_scenarios_need_other_variants(self):
        """The oracle's variant 0 check rejects each scenario with another sighashInfo."""
        vectors = oracle.envelope_vectors_from_rust(ENVELOPE_VECTORS.read_text())
        variant_scenarios = [v for v in vectors if "sighash variant" in v["scenario"]
                             or "associated data" in v["scenario"]]
        self.assertEqual(len(variant_scenarios), 3)
        for vector in variant_scenarios:
            with self.subTest(scenario=vector["scenario"]):
                with self.assertRaises(AssertionError):
                    oracle.digests(bytes.fromhex(vector["tx"]))

    def test_oracle_prints_the_envelope_digests(self):
        vector = oracle.envelope_vectors_from_rust(ENVELOPE_VECTORS.read_text())[0]
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            oracle.main(["--envelope-digests", vector["tx"]])
        self.assertEqual(
            out.getvalue(), f"txid {vector['txid']}\nauth_digest {vector['auth']}\n"
        )

    def test_oracle_rejects_a_changed_envelope_digest(self):
        vector = oracle.envelope_vectors_from_rust(ENVELOPE_VECTORS.read_text())[0]
        vector["auth"] = "00" * 32
        with self.assertRaises(AssertionError):
            oracle.check_envelope_vector(vector)


if __name__ == "__main__":
    unittest.main()
