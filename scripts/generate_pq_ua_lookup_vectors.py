#!/usr/bin/env python3
"""Generate the shared vectors for post-quantum lookup strings.

A PQ lookup string is a ZIP 316 Revision 2 `tu` Unified Address whose only data item is
one post-quantum receiver (typecode 0x04, whose 33 bytes of data are a scheme byte and the
32-byte commitment). The address RPCs of
Zakura, lightwalletd and ztreamer accept it in place of a transparent address. These
vectors pin which strings each of them accepts, and the canonical string a reply carries.

Each case records two answers, because some strings need both:

- `ua_valid`: whether a PQ-aware ZIP 316 parser serving `network` accepts the string.
  "PQ-aware" means that it treats typecode 0x04 as a transparent receiver with 33 bytes
  of data, defined in Revision 2 alone (so 0x04 makes a `zu` or Revision 0 address
  invalid), and enforces the companion rule: an address with a PQ receiver must not also
  hold a P2PKH, P2SH or Sapling receiver. An unknown receiver beside it is ignored, as
  ZIP 316 requires. Each Orchard or Sapling receiver is a real one from the ZIP 316 test
  vectors, so a strict parser that checks receiver contents agrees.
- `lookup_eligible`: whether the address RPCs accept the string. That needs a valid
  Revision 2 `tu` address for `network` whose only data item is one PQ receiver, at most
  256 characters long. Address Expiry (0xE0, 0xE1) and unknown SHOULD-understand metadata
  items do not affect eligibility.

An eligible case also gives `canonical`, the lowercase, metadata-free string that a reply
carries, and the key it names: `format`, `scheme` and `commitment_hex`.

The integrator cases at the end start from a public key instead of a commitment. They also
give `public_key_hex`, the published Bonsai known-answer public key in
`crates/zcash_transparent/src/pq/test_vectors/bonsai_ledger.pk.hex`, and derive the
commitment from it as the single-key rule does: the body `PUSH40(key) OP_CHECKPQSIG`,
hashed with BLAKE2b-256 personalized `ZcashIP273Script`.

The vectors are only worth having if they come from somewhere other than the code they
test, so nothing here calls the Rust crates. Bech32m, Bech32, F4Jumble, CompactSize and
the ZIP 316 item encoding are implemented from their specifications below. F4Jumble is
checked against the upstream vectors the crate carries before any vector is emitted.

Upstream `zcash_address` 0.14 reads 0x04 as an unknown receiver of any length, so it
accepts the `zu`, Revision 0 and wrong-length cases that a PQ-aware parser rejects. It
also departs from BIP 350 in two cases these vectors follow the specification for: it
rejects an all-uppercase string, and it ignores non-zero padding bits.

Usage:
    python3 scripts/generate_pq_ua_lookup_vectors.py            # write the JSON file
    python3 scripts/generate_pq_ua_lookup_vectors.py --check    # self-test, and compare
                                                                # with the JSON file
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
UPSTREAM_F4JUMBLE_VECTORS = (
    REPO_ROOT / "crates/zcash_address/src/kind/unified/f4jumble/test_vectors.rs"
)
OUTPUT = REPO_ROOT / "crates/zcash_address/src/kind/unified/pq_ua_lookup_vectors.json"
BONSAI_PUBLIC_KEY = (
    REPO_ROOT / "crates/zcash_transparent/src/pq/test_vectors/bonsai_ledger.pk.hex"
)

# ZIP 316 typecodes. The post-quantum code is provisional until a ZIP assigns it.
P2PKH = 0x00
P2SH = 0x01
SAPLING = 0x02
ORCHARD = 0x03
PQ_BONSAI = 0x04
# 0x05 is the provisional hybrid Ironwood code. A reader with hybrid support reads a lone
# 0x05 item as a hybrid receiver, so the unassigned code used here is the next one up.
UNKNOWN_DATA = 0x06
SHOULD_UNDERSTAND = 0xC3
EXPIRY_HEIGHT = 0xE0
EXPIRY_TIME = 0xE1
MUST_UNDERSTAND = 0xE2

# Typecode 0x04 implies output format 0. The receiver's first data byte is the scheme;
# Bonsai is scheme 1.
PQ_FORMAT = 0
PQ_SCHEME = 1
BONSAI_PUBLIC_KEY_BYTES = 40

# The single-key body's signature check, and the personalization of a format 0 commitment.
OP_CHECKPQSIG = 0xBA
COMMITMENT_PERSONALIZATION = b"ZcashIP273Script"

NETWORKS = ("main", "test", "regtest")
HRP_TU = {"main": "tu", "test": "tutest", "regtest": "turegtest"}
HRP_ZU = {"main": "zu", "test": "zutest", "regtest": "zuregtest"}
HRP_R0 = {"main": "u", "test": "utest", "regtest": "uregtest"}
HRP_TPQ = {"main": "tpq", "test": "tpqtest", "regtest": "tpqregtest"}
PADDING_LEN = 16

# The longest string the address RPCs decode. ZIP 316 allows Unified Addresses of several
# MiB, and F4Jumble runs over the whole string, so servers refuse longer strings first.
MAX_LOOKUP_LENGTH = 256


# --- F4Jumble (ZIP 316) -------------------------------------------------------------

OUTBYTES = 64
# Revision 2 lowered the minimum to 38 bytes: one P2PKH item (22 bytes) and the padding.
VALID_LENGTH = range(38, 4_194_368 + 1)
ROUND_OFFSET = 13


def _personalization(prefix: bytes, round_: int, block: int | None) -> bytes:
    personal = bytearray(prefix + b"\0\0\0")
    personal[ROUND_OFFSET] = round_
    if block is not None:
        personal[ROUND_OFFSET + 1 :] = block.to_bytes(2, "little")
    assert len(personal) == 16
    return bytes(personal)


def _blake2b(data: bytes, personal: bytes, length: int) -> bytes:
    return hashlib.blake2b(data, digest_size=length, person=personal).digest()


def _xor(target: bytearray, source: bytes) -> None:
    for i, byte in enumerate(source[: len(target)]):
        target[i] ^= byte


def f4jumble(message: bytes) -> bytes:
    """The forward permutation: G0, H0, G1, H1 over a left/right split."""
    if len(message) not in VALID_LENGTH:
        raise ValueError(f"message length {len(message)} is out of range")
    split = min(OUTBYTES, len(message) // 2)
    left, right = bytearray(message[:split]), bytearray(message[split:])

    def g_round(round_: int) -> None:
        for block in range((len(right) + OUTBYTES - 1) // OUTBYTES):
            start = block * OUTBYTES
            chunk = bytearray(right[start : start + OUTBYTES])
            _xor(
                chunk,
                _blake2b(
                    bytes(left),
                    _personalization(b"UA_F4Jumble_G", round_, block),
                    OUTBYTES,
                ),
            )
            right[start : start + len(chunk)] = chunk

    def h_round(round_: int) -> None:
        _xor(
            left,
            _blake2b(
                bytes(right),
                _personalization(b"UA_F4Jumble_H", round_, None),
                len(left),
            ),
        )

    g_round(0)
    h_round(0)
    g_round(1)
    h_round(1)
    return bytes(left + right)


# --- Bech32 (BIP 173) and Bech32m (BIP 350) -----------------------------------------

CHARSET = "qpzry9x8gf2tvdw0s3jn54khce6mua7l"
BECH32_CONST = 1
BECH32M_CONST = 0x2BC830A3


def _polymod(values: list[int]) -> int:
    generator = [0x3B6A57B2, 0x26508E6D, 0x1EA119FA, 0x3D4233DD, 0x2A1462B3]
    chk = 1
    for value in values:
        top = chk >> 25
        chk = ((chk & 0x1FFFFFF) << 5) ^ value
        for i, coefficient in enumerate(generator):
            if (top >> i) & 1:
                chk ^= coefficient
    return chk


def _hrp_expand(hrp: str) -> list[int]:
    return [ord(c) >> 5 for c in hrp] + [0] + [ord(c) & 31 for c in hrp]


def to_words(data: bytes) -> list[int]:
    """Regroups bytes into 5-bit words, padding the last word with zero bits."""
    acc = 0
    bits = 0
    out = []
    for value in data:
        acc = (acc << 8) | value
        bits += 8
        while bits >= 5:
            bits -= 5
            out.append((acc >> bits) & 31)
    if bits:
        out.append((acc << (5 - bits)) & 31)
    return out


def encode_words(hrp: str, words: list[int], const: int = BECH32M_CONST) -> str:
    checksum_input = _hrp_expand(hrp) + words + [0, 0, 0, 0, 0, 0]
    polymod = _polymod(checksum_input) ^ const
    checksum = [(polymod >> 5 * (5 - i)) & 31 for i in range(6)]
    return hrp + "1" + "".join(CHARSET[d] for d in words + checksum)


# --- ZIP 316 item encoding ----------------------------------------------------------


def compact_size(value: int) -> bytes:
    if value < 253:
        return bytes([value])
    if value <= 0xFFFF:
        return b"\xfd" + value.to_bytes(2, "little")
    if value <= 0xFFFFFFFF:
        return b"\xfe" + value.to_bytes(4, "little")
    return b"\xff" + value.to_bytes(8, "little")


def item(typecode: int, data: bytes) -> bytes:
    return compact_size(typecode) + compact_size(len(data)) + data


def encode_ua(
    hrp: str,
    raw_items: list[bytes],
    *,
    padding_hrp: str | None = None,
    padding: bytes | None = None,
    const: int = BECH32M_CONST,
    nonzero_padding_bits: bool = False,
) -> str:
    """Encodes already-serialized items, in the order given, as a Unified Address.

    The defaults give a well-formed address. The keyword arguments break one rule each,
    for the reject cases: a padding trailer that names another HRP or has a non-zero byte,
    a Bech32 rather than Bech32m checksum, or non-zero padding bits in the last 5-bit
    word.
    """
    if padding is None:
        name = (padding_hrp if padding_hrp is not None else hrp).encode()
        padding = name + bytes(PADDING_LEN - len(name))
    jumbled = f4jumble(b"".join(raw_items) + padding)
    words = to_words(jumbled)
    if nonzero_padding_bits:
        spare = len(words) * 5 - len(jumbled) * 8
        if spare == 0:
            raise ValueError("this payload has no padding bits to set")
        words[-1] |= 1
    return encode_words(hrp, words, const)


def encode_tpq(hrp: str, commitment: bytes) -> str:
    """The withdrawn standalone `tpq` encoding: format word, scheme word, commitment."""
    return encode_words(hrp, [PQ_FORMAT, PQ_SCHEME] + to_words(commitment))


# --- Self-test ----------------------------------------------------------------------


def _parse_upstream_vectors(path: Path) -> list[tuple[bytes, bytes]]:
    text = path.read_text()
    blocks = re.findall(
        r"normal:\s*&\[(.*?)\],\s*jumbled:\s*&\[(.*?)\],", text, re.DOTALL
    )
    return [
        (
            bytes(int(b, 16) for b in re.findall(r"0x([0-9a-f]{2})", normal)),
            bytes(int(b, 16) for b in re.findall(r"0x([0-9a-f]{2})", jumbled)),
        )
        for normal, jumbled in blocks
    ]


def self_test() -> None:
    vectors = _parse_upstream_vectors(UPSTREAM_F4JUMBLE_VECTORS)
    if not vectors:
        sys.exit(f"found no upstream F4Jumble vectors in {UPSTREAM_F4JUMBLE_VECTORS}")
    for index, (normal, jumbled) in enumerate(vectors):
        got = f4jumble(normal)
        if got != jumbled:
            sys.exit(
                f"F4Jumble self-test failed on upstream vector {index}:\n"
                f"  expected {jumbled.hex()}\n  got      {got.hex()}"
            )
    # One valid string from each of BIP 173 and BIP 350, both with empty data parts, to
    # catch a checksum constant or charset mistake.
    for hrp, const, expected in (
        ("a", BECH32_CONST, "a12uel5l"),
        ("a", BECH32M_CONST, "a1lqfn3a"),
    ):
        got = encode_words(hrp, [], const)
        if got != expected:
            sys.exit(f"checksum self-test failed:\n  expected {expected}\n  got      {got}")
    # The withdrawn `tpq` string that common#778 pinned for commitment 0x20..=0x3f, which
    # exercises the 8-to-5-bit regrouping and its padding.
    expected = "tpq1qpyqsjygeyy5nzw2pf9g4jctfw9ucrzv3nxs6nvdec8yark0pa8clsffmksu"
    got = encode_tpq("tpq", COMMITMENT)
    if got != expected:
        sys.exit(f"tpq self-test failed:\n  expected {expected}\n  got      {got}")
    print(f"self-test passed: {len(vectors)} F4Jumble vectors, 3 Bech32 strings")


# --- Vector definitions -------------------------------------------------------------


def label_bytes(label: str, length: int) -> bytes:
    """Deterministic filler for receivers whose contents these vectors do not interpret."""
    out = b""
    counter = 0
    while len(out) < length:
        out += hashlib.sha256(f"{label}/{counter}".encode()).digest()
        counter += 1
    return out[:length]


# A real Orchard raw address: the Orchard receiver of the fourth ZIP 316 test vector
# (zcash-test-vectors `unified_address.py`, carried in
# `crates/zcash_address/src/kind/unified/address/test_vectors.rs`). Its `pk_d` is a valid
# Pallas point, so a strict decoder that parses the receiver accepts the vectors that hold it.
ORCHARD_RECEIVER = bytes.fromhex(
    "cecbe5e689a453a3fe10ccf7617e6c1fb382819d7fc9200a1f42092ac84a3037"
    "8f8c1fb90dff71a6d5042d"
)
# The Sapling receiver of the same vector, so `pq_and_sapling` fails only the companion rule.
SAPLING_RECEIVER = bytes.fromhex(
    "9f6e0bf90a18fc0b9b83ae9f23ad4358648638482b5def8975635b66fd8a7083"
    "35f9235a3186ec0f033f84"
)


COMMITMENT = bytes(range(0x20, 0x40))
ZERO_COMMITMENT = bytes(32)
EXPIRY_HEIGHT_DATA = (3_000_000).to_bytes(4, "little")
EXPIRY_TIME_DATA = (1_900_000_000).to_bytes(8, "little")

def pq_item(commitment: bytes, scheme: int = PQ_SCHEME) -> bytes:
    """A post-quantum receiver: the scheme byte, then the commitment."""
    return item(PQ_BONSAI, bytes([scheme]) + commitment)


def single_key_commitment(public_key: bytes) -> bytes:
    """The format 0 commitment to the single-key body of a Bonsai public key."""
    assert len(public_key) == BONSAI_PUBLIC_KEY_BYTES
    body = bytes([len(public_key)]) + public_key + bytes([OP_CHECKPQSIG])
    return hashlib.blake2b(
        body, digest_size=32, person=COMMITMENT_PERSONALIZATION
    ).digest()


def bonsai_public_key() -> bytes:
    return bytes.fromhex(BONSAI_PUBLIC_KEY.read_text().strip())


PQ = pq_item(COMMITMENT)
HEIGHT = item(EXPIRY_HEIGHT, EXPIRY_HEIGHT_DATA)
TIME = item(EXPIRY_TIME, EXPIRY_TIME_DATA)


def eligible(
    name: str,
    network: str,
    address: str,
    commitment: bytes,
    note: str,
    scheme: int = PQ_SCHEME,
) -> dict:
    return {
        "name": name,
        "network": network,
        "address": address,
        "ua_valid": True,
        "lookup_eligible": True,
        "canonical": encode_ua(HRP_TU[network], [pq_item(commitment, scheme)]),
        "format": PQ_FORMAT,
        "scheme": scheme,
        "commitment_hex": commitment.hex(),
        "note": note,
    }


def rejected(name: str, network: str, address: str, ua_valid: bool, note: str) -> dict:
    return {
        "name": name,
        "network": network,
        "address": address,
        "ua_valid": ua_valid,
        "lookup_eligible": False,
        "note": note,
    }


def flip_last_char(address: str) -> str:
    last = address[-1]
    return address[:-1] + CHARSET[(CHARSET.index(last) + 1) % 32]


def mix_case(address: str) -> str:
    """Upper-cases the first eight characters of the data part, so the string is mixed case."""
    hrp, data = address.rsplit("1", 1)
    return hrp + "1" + data[:8].upper() + data[8:]


def cases() -> list[dict]:
    out = []

    # Eligible: one PQ receiver in a `tu` address, on every network.
    for net in NETWORKS:
        tu = HRP_TU[net]
        out.append(
            eligible(
                "pq_only",
                net,
                encode_ua(tu, [PQ]),
                COMMITMENT,
                "The bare lookup string: its own canonical form.",
            )
        )
        out.append(
            eligible(
                "pq_zero_commitment",
                net,
                encode_ua(tu, [pq_item(ZERO_COMMITMENT)]),
                ZERO_COMMITMENT,
                "The probe string lightwalletd sends to learn whether the node accepts PQ addresses.",
            )
        )
        out.append(
            eligible(
                "pq_expiry_height",
                net,
                encode_ua(tu, [PQ, HEIGHT]),
                COMMITMENT,
                "Address Expiry is MUST-understand: parsed, then ignored by a lookup. The canonical form drops it.",
            )
        )
        out.append(
            eligible(
                "pq_expiry_height_and_time",
                net,
                encode_ua(tu, [PQ, HEIGHT, TIME]),
                COMMITMENT,
                "Both Address Expiry items. The canonical form drops them.",
            )
        )
        out.append(
            eligible(
                "pq_unknown_should_understand_metadata",
                net,
                encode_ua(tu, [PQ, item(SHOULD_UNDERSTAND, b"\x01\x02\x03")]),
                COMMITMENT,
                "An unknown SHOULD-understand metadata item is ignored. The canonical form drops it.",
            )
        )
        out.append(
            eligible(
                "pq_only_uppercase",
                net,
                encode_ua(tu, [PQ]).upper(),
                COMMITMENT,
                "BIP 350 accepts an all-uppercase string, and the canonical form is lowercase. Upstream "
                "zcash_address 0.14 rejects it (UnknownPrefix), so a parser built on it lowercases first.",
            )
        )
    out.append(
        eligible(
            "pq_unknown_scheme",
            "main",
            encode_ua(HRP_TU["main"], [pq_item(COMMITMENT, 7)]),
            COMMITMENT,
            "A consumer must not reject a receiver because it does not know its scheme.",
            scheme=7,
        )
    )

    # Valid Unified Addresses that are not lookup strings, plus forbidden Bonsai companion sets.
    for net in NETWORKS:
        tu = HRP_TU[net]
        out.append(
            rejected(
                "pq_and_p2pkh",
                net,
                encode_ua(tu, [item(P2PKH, label_bytes("p2pkh", 20)), PQ]),
                False,
                "An address with a PQ receiver must not contain a legacy P2PKH receiver.",
            )
        )
        out.append(
            rejected(
                "pq_and_unknown_receiver",
                net,
                encode_ua(tu, [PQ, item(UNKNOWN_DATA, label_bytes("unknown", 32))]),
                True,
                "Consumers ignore an unknown receiver beside a PQ receiver, as ZIP 316 requires, "
                "so the address is valid. A lookup takes one data item, so the unknown receiver "
                "still makes it ineligible.",
            )
        )
        out.append(
            rejected(
                "orchard_and_pq",
                net,
                encode_ua(tu, [item(ORCHARD, ORCHARD_RECEIVER), PQ]),
                True,
                "A mixed `tu` payment address with a PQ receiver and an Orchard-protocol receiver is valid but names more than a key.",
            )
        )
    main_tu = HRP_TU["main"]
    out += [
        rejected(
            "pq_and_p2sh",
            "main",
            encode_ua(main_tu, [item(P2SH, label_bytes("p2sh", 20)), PQ]),
            False,
            "An address with a PQ receiver must not contain a legacy P2SH receiver.",
        ),
        rejected(
            "pq_and_sapling",
            "main",
            encode_ua(main_tu, [item(SAPLING, SAPLING_RECEIVER), PQ]),
            False,
            "An address with a PQ receiver must not contain a Sapling receiver.",
        ),
        rejected(
            "p2pkh_orchard_and_pq",
            "main",
            encode_ua(
                main_tu,
                [
                    item(P2PKH, label_bytes("p2pkh", 20)),
                    item(ORCHARD, ORCHARD_RECEIVER),
                    PQ,
                ],
            ),
            False,
            "P2PKH alongside Orchard and a PQ receiver is invalid; catches adjacency-only validators.",
        ),
        rejected(
            "orchard_pq_and_unknown_receiver",
            "main",
            encode_ua(
                main_tu,
                [
                    item(ORCHARD, ORCHARD_RECEIVER),
                    PQ,
                    item(UNKNOWN_DATA, label_bytes("unknown", 32)),
                ],
            ),
            True,
            "Orchard plus a PQ receiver plus an unknown receiver is valid: Consumers ignore the "
            "unknown receiver, as ZIP 316 requires.",
        ),
        rejected(
            "orchard_and_pq_with_metadata",
            "main",
            encode_ua(
                main_tu,
                [
                    item(ORCHARD, ORCHARD_RECEIVER),
                    PQ,
                    item(SHOULD_UNDERSTAND, b"\x01\x02"),
                    HEIGHT,
                ],
            ),
            True,
            "Permitted metadata items do not count as forbidden companion receivers alongside a PQ receiver and Orchard.",
        ),
        rejected(
            "orchard_and_unknown_receiver",
            "main",
            encode_ua(
                HRP_ZU["main"],
                [
                    item(ORCHARD, ORCHARD_RECEIVER),
                    item(UNKNOWN_DATA, label_bytes("unknown", 32)),
                ],
            ),
            True,
            "A valid address without a PQ receiver with an unknown receiver remains valid for forward compatibility.",
        ),
        rejected(
            "p2pkh_only",
            "main",
            encode_ua(main_tu, [item(P2PKH, label_bytes("p2pkh", 20))]),
            True,
            "A 38-byte Revision 2 address, the shortest allowed, with no PQ receiver.",
        ),
        rejected(
            "unknown_receiver_only",
            "main",
            encode_ua(main_tu, [item(UNKNOWN_DATA, label_bytes("unknown", 32))]),
            True,
            "Typecode 0x06 is unassigned, so it is not a PQ receiver here.",
        ),
        rejected(
            "orchard_and_pq_revision_0",
            "main",
            encode_ua(
                HRP_R0["main"], [item(ORCHARD, ORCHARD_RECEIVER), PQ]
            ),
            False,
            "A Revision 0 payment address with a PQ receiver. Typecode 0x04 is defined for "
            "Revision 2 alone, so Consumers reject it beside Orchard too.",
        ),
        rejected(
            "pq_over_length_cap",
            "main",
            encode_ua(
                main_tu, [PQ, item(SHOULD_UNDERSTAND, label_bytes("filler", 200))]
            ),
            True,
            f"A valid address longer than {MAX_LOOKUP_LENGTH} characters, refused before decoding.",
        ),
    ]

    # Invalid strings: rules that ZIP 316, BIP 350 or the PQ receiver impose.
    for net in NETWORKS:
        tu, other = HRP_TU[net], HRP_TU["test" if net == "main" else "main"]
        out += [
            rejected(
                "pq_wrong_network",
                net,
                encode_ua(other, [PQ]),
                False,
                "A lookup string for another network.",
            ),
            rejected(
                "pq_in_zu",
                net,
                encode_ua(HRP_ZU[net], [PQ]),
                False,
                "A `zu` address must not hold a transparent receiver, and 0x04 is one.",
            ),
            rejected(
                "pq_only_revision_0",
                net,
                encode_ua(HRP_R0[net], [PQ]),
                False,
                "A Revision 0 address needs a shielded receiver, and 0x04 is transparent.",
            ),
            rejected(
                "tpq",
                net,
                encode_tpq(HRP_TPQ[net], COMMITMENT),
                False,
                "The withdrawn standalone `tpq` string.",
            ),
        ]

    out += [
        rejected(
            "orchard_and_pq_in_zu",
            "main",
            encode_ua(HRP_ZU["main"], [item(ORCHARD, ORCHARD_RECEIVER), PQ]),
            False,
            "0x04 is transparent, so it is barred from `zu` beside a shielded receiver too.",
        ),
        rejected(
            "duplicate_pq",
            "main",
            encode_ua(main_tu, [PQ, pq_item(ZERO_COMMITMENT)]),
            False,
            "Two items with typecode 0x04.",
        ),
        rejected(
            "duplicate_expiry_height",
            "main",
            encode_ua(main_tu, [PQ, HEIGHT, HEIGHT]),
            False,
            "Two items with typecode 0xE0.",
        ),
        rejected(
            "items_out_of_order",
            "main",
            encode_ua(main_tu, [HEIGHT, PQ]),
            False,
            "Items must be in ascending typecode order.",
        ),
        rejected(
            "unknown_must_understand_metadata",
            "main",
            encode_ua(main_tu, [PQ, item(MUST_UNDERSTAND, b"\x00")]),
            False,
            "An unknown MUST-understand item (0xE2) makes the address invalid.",
        ),
        rejected(
            "metadata_only",
            "main",
            encode_ua(main_tu, [item(SHOULD_UNDERSTAND, label_bytes("m", 20)), HEIGHT]),
            False,
            "An address needs at least one data item.",
        ),
        rejected(
            "expiry_height_3_bytes",
            "main",
            encode_ua(main_tu, [PQ, item(EXPIRY_HEIGHT, EXPIRY_HEIGHT_DATA[:3])]),
            False,
            "A malformed expiry item. Catches code that drops metadata before validating it.",
        ),
        rejected(
            "expiry_time_4_bytes",
            "main",
            encode_ua(main_tu, [PQ, item(EXPIRY_TIME, EXPIRY_TIME_DATA[:4])]),
            False,
            "A malformed expiry item: Address Expiry Time is 8 bytes.",
        ),
    ]
    for length in (0, 20):
        data = bytes(range(length))
        # An empty receiver leaves too few bytes to jumble, so metadata pads the address.
        filler = [item(SHOULD_UNDERSTAND, bytes(20))] if length < 20 else []
        out.append(
            rejected(
                f"pq_receiver_{length}_bytes",
                "main",
                encode_ua(main_tu, [item(PQ_BONSAI, data)] + filler),
                False,
                "A PQ receiver's data is exactly 33 bytes: a scheme byte and a 32-byte commitment.",
            )
        )
    out += [
        rejected(
            "pq_receiver_32_bytes_bare_commitment",
            "main",
            encode_ua(main_tu, [item(PQ_BONSAI, COMMITMENT)]),
            False,
            "A bare 32-byte commitment, without the scheme byte, is not a PQ receiver.",
        ),
        rejected(
            "pq_receiver_34_bytes_with_format_prefix",
            "main",
            encode_ua(
                main_tu, [item(PQ_BONSAI, bytes([PQ_FORMAT, PQ_SCHEME]) + COMMITMENT)]
            ),
            False,
            "A 34-byte payload prepending the format byte (00) to the scheme and commitment is "
            "invalid: the typecode implies the format.",
        ),
    ]

    bare = encode_ua(main_tu, [PQ])
    with_height = encode_ua(main_tu, [PQ, HEIGHT])
    out += [
        rejected(
            "non_minimal_compact_size_typecode",
            "main",
            encode_ua(
                main_tu,
                [b"\xfd\x04\x00" + compact_size(33) + bytes([PQ_SCHEME]) + COMMITMENT],
            ),
            False,
            "The typecode 0x04 written as a 3-byte CompactSize.",
        ),
        rejected(
            "non_minimal_compact_size_length",
            "main",
            encode_ua(
                main_tu,
                [compact_size(PQ_BONSAI) + b"\xfd\x21\x00" + bytes([PQ_SCHEME]) + COMMITMENT],
            ),
            False,
            "The length 33 written as a 3-byte CompactSize.",
        ),
        rejected(
            "padding_names_other_hrp",
            "main",
            encode_ua(main_tu, [PQ], padding_hrp="tutest"),
            False,
            "The 16-byte padding must hold the HRP the string carries.",
        ),
        rejected(
            "padding_nonzero_byte",
            "main",
            encode_ua(
                main_tu, [PQ], padding=b"tu" + bytes(PADDING_LEN - 3) + b"\x01"
            ),
            False,
            "The bytes after the HRP in the padding must be zero.",
        ),
        rejected(
            "nonzero_padding_bits",
            "main",
            encode_ua(main_tu, [PQ, HEIGHT], nonzero_padding_bits=True),
            False,
            "The 57-byte payload leaves 4 padding bits in the last 5-bit word, and they must be zero "
            "(BIP 173). Upstream zcash_address 0.14 does not check them, so a parser built on it must.",
        ),
        rejected(
            "bech32_checksum",
            "main",
            encode_ua(main_tu, [PQ], const=BECH32_CONST),
            False,
            "A Bech32 (BIP 173) checksum: Unified Addresses use Bech32m.",
        ),
        rejected(
            "bad_checksum",
            "main",
            flip_last_char(bare),
            False,
            "The last checksum character changed.",
        ),
        rejected(
            "bad_checksum_with_expiry",
            "main",
            flip_last_char(with_height),
            False,
            "The last checksum character changed, on a string with metadata.",
        ),
        rejected(
            "mixed_case",
            "main",
            mix_case(bare),
            False,
            "BIP 350 rejects a string of mixed case.",
        ),
        rejected(
            "leading_space",
            "main",
            " " + bare,
            False,
            "Parsers do not trim whitespace.",
        ),
        rejected(
            "trailing_newline",
            "main",
            bare + "\n",
            False,
            "Parsers do not trim whitespace.",
        ),
        rejected(
            "too_short",
            "main",
            encode_words(
                main_tu,
                to_words(item(UNKNOWN_DATA, b"\x00") + b"tu" + bytes(PADDING_LEN - 2)),
            ),
            False,
            "19 bytes, below the 38-byte minimum. F4Jumble is undefined at this length, so "
            "the bytes are not jumbled; a parser rejects the length first.",
        ),
    ]

    out += integrator_cases()
    return out


def integrator_cases() -> list[dict]:
    """Cases for an integrator who starts from a public key rather than a commitment.

    Each `bonsai_key` case pays the published Bonsai known-answer public key, so an
    integrator can check its whole path, public key to commitment to address, on every
    network. The cases that hold the key carry `public_key_hex` beside `commitment_hex`.
    """
    public_key = bonsai_public_key()
    commitment = single_key_commitment(public_key)
    mode_note = (
        " The key's mode (regular or custody) does not appear in the address: the same "
        "seed gives a different key, and so a different address, in each mode, and a wallet "
        "keeps the mode with the seed."
    )
    out = []
    for net in NETWORKS:
        tu = HRP_TU[net]
        case = eligible(
            "bonsai_key",
            net,
            encode_ua(tu, [pq_item(commitment)]),
            commitment,
            "The lookup string of the published Bonsai known-answer public key: the "
            "single-key body PUSH40(key) OP_CHECKPQSIG, its BLAKE2b-256 commitment "
            "personalized ZcashIP273Script, then the receiver (scheme 1, commitment)."
            + mode_note,
        )
        case["public_key_hex"] = public_key.hex()
        out.append(case)
    for net in NETWORKS:
        case = rejected(
            "bonsai_key_and_orchard",
            net,
            encode_ua(
                HRP_TU[net], [item(ORCHARD, ORCHARD_RECEIVER), pq_item(commitment)]
            ),
            True,
            "A payment address for the same key beside an Orchard receiver. It is a valid "
            "address, and a sender may pay either receiver, but a lookup takes the PQ "
            "receiver alone." + mode_note,
        )
        case["format"] = PQ_FORMAT
        case["scheme"] = PQ_SCHEME
        case["commitment_hex"] = commitment.hex()
        case["public_key_hex"] = public_key.hex()
        out.append(case)
    for net, scheme in (("test", 7), ("regtest", 7), ("main", 0), ("main", 0xFF)):
        out.append(
            eligible(
                "pq_unknown_scheme" if scheme == 7 else f"pq_unknown_scheme_{scheme}",
                net,
                encode_ua(HRP_TU[net], [pq_item(COMMITMENT, scheme)]),
                COMMITMENT,
                f"Scheme {scheme} names no parameter set yet. The receiver still parses, with "
                "its scheme byte kept, and a sender refuses to pay it rather than the parser "
                "refusing the address.",
                scheme=scheme,
            )
        )
    return out


def probes() -> dict[str, str]:
    return {
        net: encode_ua(HRP_TU[net], [pq_item(ZERO_COMMITMENT)])
        for net in NETWORKS
    }


def check_invariants(entries: list[dict]) -> None:
    """Checks the properties the cases are meant to have, so an edit cannot silently
    break one: unique names per network, the length cap, and canonical forms."""
    seen = set()
    for entry in entries:
        key = (entry["name"], entry["network"])
        if key in seen:
            sys.exit(f"duplicate case {key}")
        seen.add(key)
        address = entry["address"]
        if entry["lookup_eligible"]:
            assert len(address) <= MAX_LOOKUP_LENGTH, key
            canonical = entry["canonical"]
            assert canonical == canonical.lower(), key
            assert canonical.startswith(HRP_TU[entry["network"]] + "1"), key
        if entry["name"] == "pq_over_length_cap":
            assert len(address) > MAX_LOOKUP_LENGTH, len(address)
        if entry["name"] == "p2pkh_only":
            # 22 bytes of item and 16 of padding: the Revision 2 minimum exactly.
            assert len(address) == len("tu1") + (38 * 8 + 4) // 5 + 6, len(address)
    for net, probe in probes().items():
        assert probe.startswith(HRP_TU[net] + "1")
    lengths = {net: len(encode_ua(HRP_TU[net], [PQ])) for net in NETWORKS}
    assert lengths == {"main": 91, "test": 95, "regtest": 98}, lengths


def render() -> str:
    entries = cases()
    check_invariants(entries)
    document = {
        "description": (
            "PQ lookup-string vectors: ZIP 316 Revision 2 `tu` addresses holding one "
            "post-quantum receiver (typecode 0x04, provisional, data = scheme byte || 32-byte "
            "commitment). Written by an independent encoder from the specifications, not from "
            "this crate."
        ),
        "max_lookup_length": MAX_LOOKUP_LENGTH,
        "probe": probes(),
        "cases": entries,
    }
    return json.dumps(document, indent=2) + "\n"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--check",
        action="store_true",
        help="run the self-test and check the JSON file, without writing it",
    )
    args = parser.parse_args()

    self_test()
    text = render()
    if args.check:
        if OUTPUT.read_text() != text:
            sys.exit(f"{OUTPUT.relative_to(REPO_ROOT)} differs from what this script writes")
        print(f"{OUTPUT.relative_to(REPO_ROOT)} matches")
        return
    OUTPUT.write_text(text)
    count = len(json.loads(text)["cases"])
    print(f"wrote {count} cases to {OUTPUT.relative_to(REPO_ROOT)}")


if __name__ == "__main__":
    main()
