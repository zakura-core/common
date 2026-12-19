import contextlib
import importlib.util
import io
import struct
import sys
import unittest
from pathlib import Path


ROOT = Path(__file__).parents[2]
SCRIPT = ROOT / "scripts" / "zip248" / "oracle.py"
TESTS = ROOT / "crates" / "zcash_primitives" / "src" / "transaction" / "v7" / "tests"
VECTORS = TESTS / "vectors.rs"
ENVELOPE_VECTORS = TESTS / "envelope_vectors.rs"
DELIVERY_VECTORS = TESTS / "delivery_vectors.rs"
# The delivery vector whose entries are one byte long.
SHORTEST_DELIVERY = 1
# Payload length and Action count. A zero length still commits to one hash per Action.
DELIVERY_SHAPES = [(2048, 2), (1, 2), (253, 2), (1088, 2), (0, 1), (0, 2)]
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

    def test_coinbase_vectors_carry_their_lockbox_deposits(self):
        vectors = oracle.read_vectors(str(VECTORS))
        self.assertEqual(coinbase_deposits(vectors[3]), [(0, 18_750_000), (1, 3_125_000)])
        self.assertEqual(coinbase_deposits(vectors[4]), [])

    def test_oracle_rejects_unordered_or_unassigned_lockboxes(self):
        vector = oracle.read_vectors(str(VECTORS))[3]
        tx = bytes.fromhex(vector["tx"])
        # The second deposit's identifier follows the height, the subsidy, the count, and
        # the first deposit.
        at = tx.index(coinbase_payload(vector)) + 4 + 8 + 1 + 9
        for lockbox_id, reason in [(0, "unordered"), (2, "unassigned")]:
            with self.subTest(lockbox_id=lockbox_id):
                edited = tx[:at] + bytes([lockbox_id]) + tx[at + 1:]
                with self.assertRaisesRegex(AssertionError, reason):
                    oracle.check_plausible(edited, vector["amounts"])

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


class DeliveryVectorsTest(unittest.TestCase):
    def test_oracle_agrees_with_the_delivery_vectors(self):
        vectors = oracle.read_vectors(str(DELIVERY_VECTORS))
        self.assertEqual(len(vectors), len(DELIVERY_SHAPES))
        for vector, (length, count) in zip(vectors, DELIVERY_SHAPES):
            with self.subTest(txid=vector["txid"]):
                self.assertEqual(ironwood_variant(vector["tx"]), 2)
                payload_len, payloads = delivery_of(vector["tx"])
                self.assertEqual((payload_len, len(payloads)), (length, count))
                if length == 0:
                    self.assertEqual(payloads, [b""] * count)
                self.assertGreater(oracle.check_vector(vector), 0)

    def test_delivery_digest_matches_known_answers(self):
        entry_hash = oracle.H(b"ZTxIdIrnDlvEHash", b"\xab")
        self.assertEqual(
            entry_hash.hex(),
            "b8d271ecacce6799b1253cee23fe8701771853a92df0c954bd0a9d028dac609e")
        for length, entries, digest in [
            (0, [b""],
             "707a3141fcb15951514d3a6695b827c6f53f27806ace5610386908b90a9a23ed"),
            (0, [b"", b""],
             "c495ff287b8dfd1c799abe71e97763d48ec7ebf61c8ed45ead7c4baa0cb0522e"),
            (1, [b"\xab"],
             "3f34e9506914b36b396c41323e00c2517383266491ee12c0277a88c615e2416d"),
            (3, [bytes([0, 1, 2]), bytes([3, 4, 5])],
             "bf56ab306f1f3984a3668d490a7a6471d85b29d080f2bf7fd5049dbd58bbe1d6"),
            (1088, [b"\x01" * 1088, b"\x02" * 1088],
             "5b7ce30209d3db918e8caa262edfcf80ead3c5bc5790017663f34d6aded9c9b1"),
        ]:
            with self.subTest(length=length):
                self.assertEqual(oracle.delivery_digest(length, entries).hex(), digest)

    def test_delivery_signatures_name_the_delivery_variant(self):
        vector = oracle.read_vectors(str(DELIVERY_VECTORS))[SHORTEST_DELIVERY]
        label, digest = next((label, d) for label, d in vector["sigs"] if label == "s 4 b")
        txid, _, _ = oracle.digests(bytes.fromhex(vector["tx"]))
        amounts, scripts = vector["amounts"], vector["scripts"]
        named = oracle.signature_digest(txid, amounts, scripts, [], 4, 2, b"")
        variant_0 = oracle.signature_digest(txid, amounts, scripts, [], 4, 0, b"")
        self.assertEqual(named.hex(), digest, label)
        self.assertNotEqual(variant_0.hex(), digest, label)

    def test_oracle_rejects_malformed_delivery_entries(self):
        vector = oracle.read_vectors(str(DELIVERY_VECTORS))[SHORTEST_DELIVERY]
        length, entries = delivery_of(vector["tx"])
        n = len(entries)
        body = b"".join(entries)
        too_long = oracle.MAX_DELIVERY_LEN + 1
        for tail, reason in [
            (oracle.cs(0) + body, "trailing bytes"),
            (b"\xfd\x00\x00", "non-canonical"),
            (oracle.cs(too_long) + bytes(too_long * n), "too long"),
            (b"\xfd" + struct.pack("<H", length) + body, "non-canonical"),
            (b"\xfe" + struct.pack("<I", length) + body, "non-canonical"),
            (b"\xff" + struct.pack("<Q", length) + body, "non-canonical"),
            (oracle.cs(length) + body[:-1], "truncated"),  # the last entry cut short
            (oracle.cs(length) + body[:-length], "truncated"),  # an entry missing
            (oracle.cs(length) + body + entries[0], "trailing bytes"),  # an extra entry
            (oracle.cs(length) + body + b"\x07", "trailing bytes"),
        ]:
            with self.subTest(tail=tail[:9].hex(), reason=reason):
                edited = with_ironwood_payload(
                    vector["tx"], lambda p: p[:-delivery_size(length, n)] + tail)
                with self.assertRaisesRegex(AssertionError, reason):
                    oracle.digests(edited)

    def test_oracle_rejects_delivery_payloads_without_actions(self):
        vector = oracle.read_vectors(str(DELIVERY_VECTORS))[SHORTEST_DELIVERY]
        length, _ = delivery_of(vector["tx"])
        no_actions = oracle.cs(0)
        flags = b"\x00"
        for payload in [no_actions, no_actions + flags + oracle.cs(length)]:
            with self.subTest(payload=payload.hex()):
                edited = with_ironwood_payload(vector["tx"], lambda _: payload)
                with self.assertRaises(AssertionError):
                    oracle.digests(edited)

    def test_oracle_rejects_inconsistent_variants(self):
        vector = oracle.read_vectors(str(DELIVERY_VECTORS))[SHORTEST_DELIVERY]
        header, _, deltas, effects, auths = oracle.parse(bytes.fromhex(vector["tx"]))
        auths = [(t, 0 if t == 4 else v, p) for t, v, p in auths]
        with self.assertRaisesRegex(AssertionError, "inconsistent"):
            oracle.parse(encode(header, deltas, effects, auths))

    def test_oracle_rejects_the_delivery_variant_before_nu9(self):
        vector = oracle.read_vectors(str(DELIVERY_VECTORS))[SHORTEST_DELIVERY]
        nu8 = oracle.parse(bytes.fromhex(oracle.read_vectors(str(VECTORS))[0]["tx"]))[1]
        tx = bytearray.fromhex(vector["tx"])
        tx[8:12] = struct.pack("<I", nu8)
        with self.assertRaisesRegex(AssertionError, "before NU9"):
            oracle.check_plausible(bytes(tx), vector["amounts"])


def encode(header, deltas, effects, auths):
    """Encodes a v7 transaction from the parts `oracle.parse` returns."""
    out = header + oracle.cs(len(deltas))
    out += b"".join(oracle.cs(t) + oracle.cs(v) + struct.pack("<q", x) for t, v, x in deltas)
    for entries in (effects, auths):
        out += oracle.cs(len(entries))
        out += b"".join(oracle.cs(t) + oracle.cs(v) + oracle.cs(len(p)) + p
                        for t, v, p in entries)
    return out


def with_ironwood_payload(tx, edit):
    """Re-encodes `tx` with `edit` applied to its Ironwood effecting payload."""
    header, _, deltas, effects, auths = oracle.parse(bytes.fromhex(tx))
    effects = [(t, v, edit(p) if t == 4 else p) for t, v, p in effects]
    return encode(header, deltas, effects, auths)


def delivery_of(tx):
    """The length of the delivery entries of `tx`, and the entries."""
    _, _, _, effects, _ = oracle.parse(bytes.fromhex(tx))
    payload = dict((t, p) for t, _, p in effects)[4]
    return oracle.orchard_effects(payload, 2)[2]


def delivery_size(length, n):
    """The size of the encoding of `n` delivery entries of `length` bytes."""
    return len(oracle.cs(length)) + n * length


def ironwood_variant(tx):
    _, _, _, effects, _ = oracle.parse(bytes.fromhex(tx))
    return dict((t, v) for t, v, _ in effects)[4]


def coinbase_payload(vector):
    _, _, _, effects, _ = oracle.parse(bytes.fromhex(vector["tx"]))
    return dict((t, p) for t, _, p in effects)[1]


def coinbase_deposits(vector):
    return oracle.coinbase_effects(coinbase_payload(vector))[2]


if __name__ == "__main__":
    unittest.main()
