"""Independent ZIP 248/273/317 encoding and digest checks for signed PQ transparent fixtures."""
import json
import struct
from pathlib import Path

from .oracle import H, cs, digests, pq_coin, pq_signature_digests

CORPUS = Path(__file__).resolve().parents[2] / "crates/zcash_primitives/tests/pq_vectors.json"
# Upgrade, authorization, legacy inputs, PQ inputs, threshold and key count.
CASES = {
    "single": ("NU8", "individual", 0, 1, 1, 1),
    "mixed": ("NU8", "individual", 1, 2, 1, 2),
    "threshold": ("NU8", "individual", 0, 2, 2, 3),
    "shared": ("NU9", "shared", 0, 2, 1, 1),
    "shared-threshold": ("NU9", "shared", 0, 2, 2, 3),
    "paired-individual": ("NU9", "individual", 0, 2, 1, 1),
    "paired-shared": ("NU9", "shared", 0, 2, 1, 1),
}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sized(data):
    return cs(len(data)) + data


def push(data):
    if len(data) <= 75:
        return bytes([len(data)]) + data
    if len(data) <= 255:
        return bytes([76, len(data)]) + data
    return b"\x4d" + struct.pack("<H", len(data)) + data


def authorization(vector, coin, index):
    keys = [bytes.fromhex(k) for k in vector["keys"]]
    check(len(set(keys)) == len(keys) and all(len(k) == 40 for k in keys), "distinct Bonsai keys")
    required = vector["required"]
    if required == 1:
        keys = [keys[0] if len(keys) == 1 else keys[index]]
    else:
        keys.sort()
    body = push(keys[0]) + b"\xba"
    if required > 1:
        body += b"".join(push(key) + b"\xbc" for key in keys[1:])
        body += bytes([80 + required, 0x9c])
    check(H(b"ZcashIP273Script", body).hex() == coin["commitment"], "script commitment")
    if vector["authorization"] == "shared" and index:
        check(not coin["signatures"], "later shared signature")
        return b""
    signatures = {bytes.fromhex(s["key"]): bytes.fromhex(s["signature"]) for s in coin["signatures"]}
    check(len(signatures) == len(coin["signatures"]) == required, "signature count")
    check(signatures.keys() <= set(keys), "signer membership")
    check(all(len(sig) == 7812 for sig in signatures.values()), "Bonsai signature size")
    return b"".join(push(signatures.get(key, b"")) for key in reversed(keys)) + push(body)


def outpoints(inputs):
    return cs(len(inputs)) + b"".join(
        bytes.fromhex(i["outpoint"]) + struct.pack("<I", i["sequence"]) for i in inputs
    )


def input_size(script):
    # Outpoint, sequence, sighash info and CompactSize-prefixed script.
    return 36 + 4 + 2 + len(sized(script))


def fee_actions(legacy_scripts, pq_scripts, output_bytes, *, shared=False):
    """Count finalized input bytes, weighting later shared inputs like legacy inputs."""
    sizes = [input_size(s) for s in pq_scripts]
    weight = 5 * sum(map(input_size, legacy_scripts)) + sum(sizes)
    if shared:
        weight += 4 * sum(sizes[1:])
    return max(2, (weight + 799) // 800, (output_bytes + 33) // 34)


def verify(vector):
    legacy, pq = vector["legacy"], vector["pq"]
    shape = (vector["upgrade"], vector["authorization"], len(legacy), len(pq),
             vector["required"], len(vector["keys"]))
    check(shape == CASES.get(vector["case"]), "case inputs and signing policy")
    shared = vector["authorization"] == "shared"
    check(vector["branch"] == {"NU8": 0x42E13092, "NU9": 0x3D9F4C21}[vector["upgrade"]], "branch")
    check(len({i["outpoint"] for i in pq + legacy}) == len(pq + legacy), "distinct inputs")
    if shared:
        check(vector["upgrade"] == "NU9" and len(pq) >= 2 and not legacy, "shared eligibility")
        check(len({(i["sequence"], i["commitment"]) for i in pq}) == 1, "shared policy")
    legacy_scripts = [bytes.fromhex(i["script_sig"]) for i in legacy]
    scripts = [authorization(vector, coin, i) for i, coin in enumerate(pq)]
    output = pq_coin(vector["sent"], 0, 1, bytes.fromhex(vector["destination"]))
    actions = fee_actions(legacy_scripts, scripts, len(output), shared=shared)
    fee = vector["fee"]
    rate = {"paired-individual": 5500, "paired-shared": 10000}.get(vector["case"], 5000)
    check(actions == vector["actions"] and fee == actions * rate, "ZIP 317 fee for this case")
    check(sum(i["value"] for i in legacy + pq) == vector["sent"] + fee, "balance")
    header = struct.pack("<IIII", 0x80000007, 0x8787A320, vector["branch"], vector["expiry"])
    deltas = b"\x02\x00\x00" + struct.pack("<q", fee) + b"\x05\x00" + struct.pack("<q", -fee)
    effects = outpoints(legacy) + b"\x00" + outpoints(pq) + b"\x01" + output
    effects += struct.pack("<I", vector["lock_time"])
    auth = b"".join(b"\x01\x00" + sized(s) for s in legacy_scripts)
    auth += b"".join(bytes([1, int(shared)]) + sized(s) for s in scripts)
    wire = header + deltas + b"\x01\x00\x00" + sized(effects) + b"\x01\x00\x00" + sized(auth)
    check(wire.hex() == vector["tx"] and len(wire) == vector["bytes"], "transaction encoding")
    txid, commitment, _ = digests(wire, variant0_only=not shared)
    check(txid.hex() == vector["txid"] and commitment.hex() == vector["auth"], "identity")
    coins = [(i["value"], 0, 1, bytes.fromhex(i["commitment"])) for i in pq]
    if shared:
        spent = H(b"ZTxPqSpentOutHsh", b"".join(pq_coin(*c) for c in coins))
        digest = H(b"ZcashSigHash_v7_", b"\x01" + txid + spent + b"\x00\x00")
        hashes = [digest] * len(coins)
    else:
        hashes = pq_signature_digests(wire, [i["value"] for i in legacy],
                                      [bytes.fromhex(i["script"]) for i in legacy], coins)
    check([h.hex() for h in hashes] == [i["digest"] for i in pq], "signing digest")
    check(vector["valid"] is True, "expected verdict")


def verify_file(path=CORPUS):
    if not __debug__:
        raise RuntimeError("ZIP 248 oracle requires Python assertions")
    data = json.loads(path.read_text())
    vectors = data["vectors"]
    check(data["version"] == 1, "corpus version")
    check(len(vectors) == len(CASES) and {v["case"] for v in vectors} == CASES.keys(), "case list")
    for vector in vectors:
        try:
            verify(vector)
        except (AssertionError, ValueError) as error:
            raise ValueError(f"{vector['case']}: {error}") from error
    by_name = {v["case"]: v for v in vectors}
    a, b = by_name["paired-individual"], by_name["paired-shared"]
    check(a["txid"] == b["txid"] and a["auth"] != b["auth"], "paired commitments")
    check(a["pq"][0]["digest"] != b["pq"][0]["digest"], "paired signing messages")
    return len(vectors)
