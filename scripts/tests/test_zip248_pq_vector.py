"""Independently encode the mixed v7 payment and check its frozen Rust vectors."""

import re
import struct
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts" / "zip248"))
from oracle import H, cs, digests, signature_digest

VECTOR = ROOT / "crates/zcash_primitives/src/transaction/v7/tests/pq_vectors.rs"


def sized(data):
    return cs(len(data)) + data


def vector(items):
    return cs(len(items)) + b"".join(items)


def bundle(kind, payload):
    return cs(kind) + cs(0) + sized(payload)


def outpoint(txid_byte, index):
    return bytes([txid_byte]) * 32 + struct.pack("<I", index)


def pq_output(value, commitment_byte):
    return struct.pack("<qBB", value, 0, 1) + bytes([commitment_byte]) * 32


def auth_record(script):
    return sized(b"\x00") + sized(script)


class PqVectorTest(unittest.TestCase):
    def test_mixed_v7_payment(self):
        # Encode the logical fixture independently of the Rust writer and frozen bytes.
        header = struct.pack("<IIIII", 0x80000007, 0xfffffff7, 0xfffffffe, 0, 100)
        deltas = vector([cs(kind) + cs(0) + struct.pack("<q", delta)
                         for kind, delta in [(0, 500), (5, -1000), (7, 500)]])

        legacy_input = outpoint(1, 0) + struct.pack("<I", 0xffffffff)
        legacy_outputs = [struct.pack("<q", amount) + sized(script)
                          for amount, script in [(300, b"\x52"), (200, b"\x53")]]
        legacy_effects = vector([legacy_input]) + vector(legacy_outputs)

        inputs = [(outpoint(2, 5), 0xfffffffe), (outpoint(3, 1), 0)]
        pq_inputs = [prevout + struct.pack("<I", sequence) for prevout, sequence in inputs]
        pq_effects = vector(pq_inputs) + vector([pq_output(400, 0x11), pq_output(600, 0x22)])
        pq_auth = auth_record(bytes.fromhex("02aabb0151")) + auth_record(bytes.fromhex("0151"))

        effects = vector([bundle(0, legacy_effects), bundle(7, pq_effects)])
        auth = vector([bundle(0, auth_record(b"\x51")), bundle(7, pq_auth)])
        wire = header + deltas + effects + auth
        txid, auth_commitment, _ = digests(wire)

        spent = [pq_output(700, 0x33), pq_output(800, 0x44)]
        spent_digest = H(b"ZTxPqSpentOutHsh", b"".join(spent))
        sighashes = []
        for index, (prevout, sequence) in enumerate(inputs):
            context = spent_digest + prevout + spent[index] + struct.pack("<IH", sequence, index)
            sighashes.append(signature_digest(txid, [1000], [b"\x51"], 7, 0, context))

        # The Rust fixture splits long strings across lines and stores sighashes as an array.
        source = VECTOR.read_text()
        expected = {
            "TX": [wire],
            "TXID": [txid],
            "AUTH_COMMITMENT": [auth_commitment],
            "PQ_EFFECTS_DIGEST": [H(b"ZTxIdPqTrnspHash", pq_effects)],
            "PQ_AUTH_DIGEST": [H(b"ZTxAuthPqTrnHash", pq_auth)],
            "PQ_SIGHASHES": sighashes,
        }
        for name, values in expected.items():
            with self.subTest(constant=name):
                definition = re.search(rf"\bconst {name}: [^=]+=(.*?);", source, re.DOTALL)
                self.assertIsNotNone(definition)
                fragments = re.findall(r'"([0-9a-f]+)"', definition[1])
                if name == "TX":
                    fragments = ["".join(fragments)]
                self.assertEqual(fragments, [value.hex() for value in values])
