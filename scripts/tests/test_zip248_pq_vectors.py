"""Checks the post-quantum vectors of `pq_vectors.rs` against the independent ZIP 248
oracle, and encodes the mixed vector from its parts independently of the Rust writer."""

import importlib.util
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

# The vectors' names in `pq_vectors.rs`.
VECTORS = ["LEGACY", "MIXED", "PQ_ONLY", "PQ_OUTPUTS", "COINBASE"]


def constants(text):
    """Reads the string constants of a Rust file by name. A constant defined as another
    constant's name takes that constant's value."""
    values = {}
    pattern = re.compile(
        r"const ([A-Z0-9_]+): &str =\s*(concat!\((.*?)\)|\"([0-9a-f]*)\"|([A-Z0-9_]+));",
        re.S,
    )
    for m in pattern.finditer(text):
        name, _, concat, literal, alias = m.groups()
        if concat is not None:
            values[name] = "".join(re.findall(r'"([0-9a-f]*)"', concat))
        elif literal is not None:
            values[name] = literal
        else:
            values[name] = values[alias]
    return values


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
        for name in VECTORS:
            with self.subTest(vector=name):
                txid, auth, _ = oracle.digests(bytes.fromhex(self.values[f"{name}_TX"]))
                self.assertEqual(txid.hex(), self.values[f"{name}_TXID"])
                self.assertEqual(auth.hex(), self.values[f"{name}_AUTH_COMMITMENT"])

    def test_every_vector_is_checked(self):
        """A transaction added to the Rust file must be added here too."""
        names = {name[: -len("_TX")] for name in self.values if name.endswith("_TX")}
        self.assertEqual(names, set(VECTORS))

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
