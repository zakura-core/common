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
OPAQUE_PAYLOAD_VECTORS = TESTS / "opaque_payload_vectors.rs"
# The opaque payloads vector whose entries are one byte long.
SHORTEST_OPAQUE_PAYLOAD = 1
# Payload length and Action count. A zero length still commits to one hash per Action.
OPAQUE_PAYLOAD_SHAPES = [(2048, 2), (1, 2), (253, 2), (1088, 2), (0, 1), (0, 2)]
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


class OpaquePayloadVectorsTest(unittest.TestCase):
    def test_oracle_agrees_with_the_opaque_payload_vectors(self):
        vectors = oracle.read_vectors(str(OPAQUE_PAYLOAD_VECTORS))
        self.assertEqual(len(vectors), len(OPAQUE_PAYLOAD_SHAPES))
        for vector, (length, count) in zip(vectors, OPAQUE_PAYLOAD_SHAPES):
            with self.subTest(txid=vector["txid"]):
                self.assertEqual(ironwood_variant(vector["tx"]), 2)
                payload_len, payloads = opaque_payloads_of(vector["tx"])
                self.assertEqual((payload_len, len(payloads)), (length, count))
                if length == 0:
                    self.assertEqual(payloads, [b""] * count)
                self.assertGreater(oracle.check_vector(vector), 0)

    def test_opaque_payloads_digest_matches_known_answers(self):
        payload_hash = oracle.H(b"ZTxIdIrnPaylLeaf", b"\xab")
        self.assertEqual(
            payload_hash.hex(),
            "3e3aeb819e5e96c1140f1490d52aa82e04bb388ec2158af3dfe540d8c5de944e")
        for length, entries, digest in [
            (0, [b""],
             "3332c73ec9a9a670f3790d5d0339362df480cdebc1edae64c3c7e769131f1866"),
            (0, [b"", b""],
             "81fce9976a3f733d0afe234659e924feb918443ef2f3147566144dfe7a95fd98"),
            (1, [b"\xab"],
             "6e62d9b371e04dc4a195df6ada5712ed3264459e39dea9b0522f6b1fd57bd9ae"),
            (3, [bytes([0, 1, 2]), bytes([3, 4, 5])],
             "ef007728c251d63cf3e1592afaecf6f652879d9cec4df154a06c208fbd1cb90c"),
            (1088, [b"\x01" * 1088, b"\x02" * 1088],
             "452a7c7621d1e8e19a164875e51b07cd5105b9d586dd402e8b4e785884a22bb5"),
        ]:
            with self.subTest(length=length):
                self.assertEqual(oracle.opaque_payloads_digest(length, entries).hex(), digest)

    def test_opaque_payloads_signatures_name_the_opaque_payload_variant(self):
        vector = oracle.read_vectors(str(OPAQUE_PAYLOAD_VECTORS))[SHORTEST_OPAQUE_PAYLOAD]
        label, digest = next((label, d) for label, d in vector["sigs"] if label == "s 4 b")
        txid, _, _ = oracle.digests(bytes.fromhex(vector["tx"]))
        amounts, scripts = vector["amounts"], vector["scripts"]
        named = oracle.signature_digest(txid, amounts, scripts, [], 4, 2, b"")
        variant_0 = oracle.signature_digest(txid, amounts, scripts, [], 4, 0, b"")
        self.assertEqual(named.hex(), digest, label)
        self.assertNotEqual(variant_0.hex(), digest, label)

    def test_oracle_rejects_malformed_opaque_payloads(self):
        vector = oracle.read_vectors(str(OPAQUE_PAYLOAD_VECTORS))[SHORTEST_OPAQUE_PAYLOAD]
        length, entries = opaque_payloads_of(vector["tx"])
        n = len(entries)
        body = b"".join(entries)
        too_long = oracle.MAX_OPAQUE_PAYLOAD_LEN + 1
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
                    vector["tx"], lambda p: p[:-opaque_payload_size(length, n)] + tail)
                with self.assertRaisesRegex(AssertionError, reason):
                    oracle.digests(edited)

    def test_oracle_rejects_opaque_payloads_without_actions(self):
        vector = oracle.read_vectors(str(OPAQUE_PAYLOAD_VECTORS))[SHORTEST_OPAQUE_PAYLOAD]
        length, _ = opaque_payloads_of(vector["tx"])
        no_actions = oracle.cs(0)
        flags = b"\x00"
        for payload in [no_actions, no_actions + flags + oracle.cs(length)]:
            with self.subTest(payload=payload.hex()):
                edited = with_ironwood_payload(vector["tx"], lambda _: payload)
                with self.assertRaises(AssertionError):
                    oracle.digests(edited)

    def test_oracle_rejects_inconsistent_variants(self):
        vector = oracle.read_vectors(str(OPAQUE_PAYLOAD_VECTORS))[SHORTEST_OPAQUE_PAYLOAD]
        header, _, deltas, effects, auths = oracle.parse(bytes.fromhex(vector["tx"]))
        auths = [(t, 0 if t == 4 else v, p) for t, v, p in auths]
        with self.assertRaisesRegex(AssertionError, "inconsistent"):
            oracle.parse(encode(header, deltas, effects, auths))

    def test_opaque_payload_vectors_require_ironwood_authorization(self):
        for vector in oracle.read_vectors(str(OPAQUE_PAYLOAD_VECTORS)):
            with self.subTest(txid=vector["txid"]):
                header, _, deltas, effects, auths = oracle.parse(bytes.fromhex(vector["tx"]))
                other_auths = [entry for entry in auths if entry[0] != 4]
                tx = encode(header, deltas, effects, other_auths)
                with self.assertRaisesRegex(AssertionError, "Ironwood authorization"):
                    oracle.check_plausible(tx, vector["amounts"])

    def test_oracle_rejects_the_opaque_payload_variant_before_nu9(self):
        vector = oracle.read_vectors(str(OPAQUE_PAYLOAD_VECTORS))[SHORTEST_OPAQUE_PAYLOAD]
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


def opaque_payloads_of(tx):
    """The length of the opaque payloads of `tx`, and the entries."""
    _, _, _, effects, _ = oracle.parse(bytes.fromhex(tx))
    payload = dict((t, p) for t, _, p in effects)[4]
    return oracle.orchard_effects(payload, 2)[2]


def opaque_payload_size(length, n):
    """The size of the encoding of `n` opaque payloads of `length` bytes."""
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
