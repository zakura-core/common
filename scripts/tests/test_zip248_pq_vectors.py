"""Checks the post-quantum vectors of `pq_vectors.rs` against the independent ZIP 248
oracle (their transaction identifiers, authorizing data commitments and the digest each
post-quantum input signs), and encodes the mixed vector from its parts independently of
the Rust writer."""

import contextlib
import importlib.util
import io
import re
import struct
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
    ("COINBASE", 0, 0, None),
]


def constants(text):
    """Reads the string constants of a Rust file, and string arrays, by name. A constant
    defined as another constant's name takes that constant's value."""
    values = {}
    pattern = re.compile(
        r"const ([A-Z0-9_]+): (?:&str|\[&str; \d+\]) =\s*"
        r"(concat!\((.*?)\)|\[(.*?)\]|\"([0-9a-f]*)\"|([A-Z0-9_]+));",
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


def pq_sighashes(tx, legacy_inputs, coins):
    """Runs the oracle's `--pq-sighashes` mode on `tx`, whose PQ inputs spend `coins`,
    and returns the digests it prints."""
    amounts = ",".join(str(LEGACY_COIN[0]) for _ in range(legacy_inputs))
    scripts = ",".join(LEGACY_COIN[1] for _ in range(legacy_inputs))
    pq = ",".join(f"{v}:{f}:{s}:{c}" for v, f, s, c in coins)
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        oracle.main(["--pq-sighashes", tx, amounts, scripts, pq])
    return [line.split()[2] for line in out.getvalue().splitlines()]


def sized(data):
    return oracle.cs(len(data)) + data


def vector(items):
    return oracle.cs(len(items)) + b"".join(items)


def outpoint(txid_byte, index):
    return bytes([txid_byte]) * 32 + struct.pack("<I", index)


def pq_output(value, commitment_byte):
    """A format 0, Bonsai (scheme 1) output."""
    return struct.pack("<qBB", value, 0, 1) + bytes([commitment_byte]) * 32


def auth_record(script):
    """An input's `sighashInfo` (variant 0) and `scriptSig`."""
    return sized(b"\x00") + sized(script)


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
                        pq_sighashes(tx, legacy_inputs, PQ_COINS[:pq_inputs]),
                        self.values[sighashes],
                    )

    def test_every_vector_is_checked(self):
        """A transaction added to the Rust file must be added here too."""
        names = {name[: -len("_TX")] for name in self.values if name.endswith("_TX")}
        self.assertEqual(names, {name for name, *_ in VECTORS})

    def test_the_pq_signature_digests_commit_to_the_coins_spent(self):
        """Another value for a spent PQ coin gives other digests."""
        changed = [(701,) + PQ_COINS[0][1:], PQ_COINS[1]]
        self.assertNotEqual(
            pq_sighashes(self.values["MIXED_TX"], 1, changed), self.values["PQ_SIGHASHES"]
        )

    def test_the_mixed_vector_encodes_its_parts(self):
        """Encodes the mixed transaction from the parts `pq_vectors.rs` builds it from,
        without the Rust writer or the pinned bytes."""
        header = struct.pack("<IIII", 0x80000007, 0xFFFFFFF7, 0x42E13092, 100)
        # Transparent (0, 0) and fee (5, 0) deltas: 2,500 zatoshis spent, 1,500 created.
        deltas = vector([oracle.cs(kind) + oracle.cs(0) + struct.pack("<q", delta)
                         for kind, delta in [(0, 1000), (5, -1000)]])

        legacy = (vector([outpoint(1, 0) + struct.pack("<I", 0xFFFFFFFF)])
                  + vector([struct.pack("<q", value) + sized(script)
                            for value, script in [(300, b"\x52"), (200, b"\x53")]]))
        pq = (vector([outpoint(2, 5) + struct.pack("<I", 0xFFFFFFFE),
                      outpoint(3, 1) + struct.pack("<I", 0)])
              + vector([pq_output(400, 0x11), pq_output(600, 0x22)]))
        lock_time = struct.pack("<I", 2_999_990)
        pq_auth = auth_record(bytes.fromhex("02aabb0151")) + auth_record(bytes.fromhex("0151"))

        def bundle(payload):
            return oracle.cs(0) + oracle.cs(0) + sized(payload)

        wire = (header + deltas
                + vector([bundle(legacy + pq + lock_time)])
                + vector([bundle(auth_record(b"\x51") + pq_auth)]))
        self.assertEqual(wire.hex(), self.values["MIXED_TX"])
        self.assertEqual(oracle.H(b"ZTxIdPqTrnspHash", pq).hex(),
                         self.values["PQ_EFFECTS_DIGEST"])
        self.assertEqual(oracle.H(b"ZTxAuthPqTrnHash", pq_auth).hex(),
                         self.values["PQ_AUTH_DIGEST"])


if __name__ == "__main__":
    unittest.main()
