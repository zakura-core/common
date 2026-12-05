"""Checks the post-quantum vectors of `pq_vectors.rs` against the independent ZIP 248
oracle: their transaction identifiers, authorizing data commitments and the digest each
post-quantum input signs."""

import contextlib
import importlib.util
import io
import re
import sys
import unittest
from pathlib import Path


ROOT = Path(__file__).parents[2]
SCRIPT = ROOT / "scripts" / "zip248" / "oracle.py"
PQ_VECTORS = (
    ROOT / "crates" / "zcash_primitives" / "src" / "transaction" / "v7" / "tests"
    / "pq_vectors.rs"
)
SPEC = importlib.util.spec_from_file_location("zip248_oracle_pq", SCRIPT)
assert SPEC and SPEC.loader
oracle = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = oracle
SPEC.loader.exec_module(oracle)

# The coins the vectors' inputs spend, as `pq_vectors.rs` builds them: each legacy input
# spends 1,000 zatoshis locked by `OP_1`, and the PQ inputs spend these format 0, Bonsai
# (scheme 1) coins in input order.
LEGACY_COIN = (1_000, "51")
PQ_COINS = [(700, 0, 1, "33" * 32), (800, 0, 1, "44" * 32)]

# Each vector: its name in `pq_vectors.rs`, how many legacy inputs and PQ inputs it has,
# and the name of its PQ signature digests, if it has PQ inputs.
VECTORS = [
    ("LEGACY", 1, 0, None),
    ("MIXED", 1, 2, "PQ_SIGHASHES"),
    ("PQ_ONLY", 0, 2, "PQ_ONLY_SIGHASHES"),
    ("PQ_OUTPUTS", 1, 0, None),
]

# Transactions in `pq_vectors.rs` that this test deliberately does not check: the earlier
# bundle type 7 framing, which no build parses any more.
NOT_CHECKED = {"BUNDLE_7"}


def constants(text):
    """Reads the string constants of a Rust file, and string arrays, by name. A constant
    defined as another constant's name takes that constant's value."""
    values = {}
    pattern = re.compile(
        r"const ([A-Z0-9_]+): (?:&str|\[&str; \d+\]) =\s*(concat!\((.*?)\)|\[(.*?)\]|\"([0-9a-f]*)\"|([A-Z0-9_]+));",
        re.S,
    )
    for m in pattern.finditer(text):
        name, _, concat, array, literal, alias = m.groups()
        if concat is not None:
            values[name] = "".join(re.findall(r'"([0-9a-f]*)"', concat))
        elif array is not None:
            values[name] = re.findall(r'"([0-9a-f]+)"', array)
        elif literal is not None:
            values[name] = literal
        else:
            values[name] = values[alias]
    return values


def pq_sighashes(tx, legacy_inputs, pq_inputs):
    """Runs the oracle's `--pq-sighashes` mode and returns the digests it prints."""
    amounts = ",".join(str(LEGACY_COIN[0]) for _ in range(legacy_inputs))
    scripts = ",".join(LEGACY_COIN[1] for _ in range(legacy_inputs))
    coins = ",".join(f"{v}:{f}:{s}:{c}" for v, f, s, c in PQ_COINS[:pq_inputs])
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        oracle.main(["--pq-sighashes", tx, amounts, scripts, coins])
    return [line.split()[2] for line in out.getvalue().splitlines()]


class PqVectorsTest(unittest.TestCase):
    def setUp(self):
        self.values = constants(PQ_VECTORS.read_text())

    def test_oracle_agrees_with_the_pq_vectors(self):
        for name, legacy_inputs, pq_inputs, sighashes in VECTORS:
            with self.subTest(vector=name):
                tx = self.values[f"{name}_TX"]
                txid, auth, _ = oracle.digests(bytes.fromhex(tx))
                self.assertEqual(txid.hex(), self.values[f"{name}_TXID"])
                self.assertEqual(auth.hex(), self.values[f"{name}_AUTH_COMMITMENT"])
                if sighashes:
                    self.assertEqual(
                        pq_sighashes(tx, legacy_inputs, pq_inputs), self.values[sighashes]
                    )

    def test_every_vector_is_checked(self):
        """A transaction added to the Rust file must be added here too, or skipped on
        purpose."""
        names = {name[: -len("_TX")] for name in self.values if name.endswith("_TX")}
        self.assertEqual(names - NOT_CHECKED, {name for name, *_ in VECTORS})

    def test_oracle_rejects_a_changed_pq_coin(self):
        """The PQ signature digests commit to the coins spent, so another value is
        another digest."""
        tx = self.values["MIXED_TX"]
        expected = self.values["PQ_SIGHASHES"]
        PQ_COINS[0] = (701,) + PQ_COINS[0][1:]
        try:
            self.assertNotEqual(pq_sighashes(tx, 1, 2), expected)
        finally:
            PQ_COINS[0] = (700,) + PQ_COINS[0][1:]


if __name__ == "__main__":
    unittest.main()
