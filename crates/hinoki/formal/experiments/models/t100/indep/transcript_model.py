#!/usr/bin/env python3
"""Model of the Hinoki Blake2s transcript, written from src/transcript/mod.rs, src/suite.rs and
src/pcs/beep/mod.rs (prove_or_verify), to check mechanically:

 (1) that the model of the squeeze/grind construction reproduces the vectors pinned in the crate's
     own tests (transcript/mod.rs: nonce 908 for "abc" at 12 bits; four challenges after 513 fields);
 (2) for the BEEP opening schedule of the Recovery stand-in, that every hash input of the honest
     prover (transcript finalisations for squeezes and grinds, work-hash inputs, binding transcript,
     mixer) is a distinct byte string, and how many there are.

Prover messages are replaced by random bytes of the right length (the input-distinctness argument
does not depend on their values).  Nothing here runs the crate's code.
"""
import hashlib, os, struct, sys, random

# ---------------------------------------------------------------- pure BLAKE2s (for XOF blocks)
IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]
SIGMA = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0],
]
M32 = 0xFFFFFFFF


def rotr(x, n):
    return ((x >> n) | (x << (32 - n))) & M32


def compress(h, block, t, last):
    m = struct.unpack("<16I", block)
    v = h[:] + IV[:]
    v[12] ^= t & M32
    v[13] ^= (t >> 32) & M32
    if last:
        v[14] ^= M32

    def G(a, b, c, d, x, y):
        v[a] = (v[a] + v[b] + x) & M32
        v[d] = rotr(v[d] ^ v[a], 16)
        v[c] = (v[c] + v[d]) & M32
        v[b] = rotr(v[b] ^ v[c], 12)
        v[a] = (v[a] + v[b] + y) & M32
        v[d] = rotr(v[d] ^ v[a], 8)
        v[c] = (v[c] + v[d]) & M32
        v[b] = rotr(v[b] ^ v[c], 7)

    for r in range(10):
        s = SIGMA[r]
        G(0, 4, 8, 12, m[s[0]], m[s[1]])
        G(1, 5, 9, 13, m[s[2]], m[s[3]])
        G(2, 6, 10, 14, m[s[4]], m[s[5]])
        G(3, 7, 11, 15, m[s[6]], m[s[7]])
        G(0, 5, 10, 15, m[s[8]], m[s[9]])
        G(1, 6, 11, 12, m[s[10]], m[s[11]])
        G(2, 7, 8, 13, m[s[12]], m[s[13]])
        G(3, 4, 9, 14, m[s[14]], m[s[15]])
    return [h[i] ^ v[i] ^ v[i + 8] for i in range(8)]


def blake2s_params(msg, digest_size=32, key=b"", fanout=1, depth=1, leaf_size=0, node_offset=0,
                   node_depth=0, inner_size=0, salt=b"", person=b""):
    """Unkeyed/keyed BLAKE2s with an explicit parameter block (RFC 7693 / BLAKE2 spec)."""
    p = bytes([digest_size, len(key), fanout, depth]) + struct.pack("<I", leaf_size)
    p += struct.pack("<I", node_offset & M32) + struct.pack("<H", (node_offset >> 32) & 0xFFFF)
    p += bytes([node_depth, inner_size]) + salt.ljust(8, b"\0") + person.ljust(8, b"\0")
    assert len(p) == 32
    h = [IV[i] ^ struct.unpack("<8I", p)[i] for i in range(8)]
    data = (key.ljust(64, b"\0") if key else b"") + msg
    if len(data) == 0:
        data = b""
    t = 0
    blocks = [data[i:i + 64] for i in range(0, len(data), 64)] or [b""]
    for i, b in enumerate(blocks):
        last = i == len(blocks) - 1
        t += len(b)
        h = compress(h, b.ljust(64, b"\0"), t, last)
    return struct.pack("<8I", *h)[:digest_size]


# self-test of the pure implementation against hashlib on parameter sets hashlib accepts
for msg in [b"", b"abc", os.urandom(64), os.urandom(65), os.urandom(200)]:
    assert blake2s_params(msg) == hashlib.blake2s(msg).digest()
    assert blake2s_params(msg, person=b"HinokiS1") == hashlib.blake2s(msg, person=b"HinokiS1").digest()
    k = os.urandom(32)
    assert blake2s_params(msg, key=k, node_offset=0xFFFF << 32) == hashlib.blake2s(
        msg, key=k, node_offset=0xFFFF << 32).digest()

UNKNOWN = 0xFFFF << 32
PERSONAL = b"HinokiS1"

# ---------------------------------------------------------------- hash-input log
LOG = []  # (oracle, bytes-or-fingerprint)


class Tracked:
    """A blake2s(person=HinokiS1) state that remembers the absorbed string (length + running copy)."""

    def __init__(self, label, name):
        self.h = hashlib.blake2s(person=PERSONAL)
        self.len = 0
        self.name = name
        self.update(struct.pack("<Q", len(label)) + label.encode())
        self.label = label

    def update(self, b):
        self.h.update(b)
        self.len += len(b)
        return self

    def finalize(self, purpose):
        d = self.h.copy().digest()
        # H-oracle input = the whole absorbed string; identify it by (label, length, digest);
        # within one state the strings are nested prefixes, so (label, length) identifies the string.
        LOG.append(("H", self.name, self.label, self.len, purpose, d))
        return d


def xof(digest, nbytes, key=b""):
    """suite::Reader: root = BLAKE2s(key, node_offset=UNKNOWN)(message); block i = BLAKE2s(fanout 0,
    depth 0, leaf 32, node_offset UNKNOWN|i, inner 32)(root)."""
    root = blake2s_params(digest, key=key, node_offset=UNKNOWN)
    LOG.append(("G", None, None, None, "xof-root", digest))
    out = b""
    i = 0
    while len(out) < nbytes:
        out += blake2s_params(root, fanout=0, depth=0, leaf_size=32, node_offset=UNKNOWN | i,
                              inner_size=32)
        i += 1
    return out[:nbytes]


WORK_DOMAIN = "Halo2 BitZ opening proof of work v1"


class Transcript:
    def __init__(self, label, name=None):
        self.s = Tracked(label, name or label)
        self.squeezes = 0
        self.grinds = 0

    def absorb_slice(self, m):
        self.s.update(b"\0" + struct.pack("<Q", len(m)))
        self.s.update(m)

    def absorb_fields(self, fields):
        # equivalent to one absorb_slice per 16-byte field (transcript/mod.rs absorb_fields)
        hdr = b"\0" + struct.pack("<Q", 16)
        self.s.update(b"".join(hdr + f for f in fields))

    def fill_sampling_bytes(self, n, purpose="squeeze"):
        self.s.update(b"\x01" + struct.pack("<Q", n))
        out = xof(self.s.finalize(purpose), n)
        self.s.update(out)
        self.squeezes += 1
        return out

    def field(self, purpose="field"):
        return self.fill_sampling_bytes(16, purpose)

    def fields(self, k, purpose="field"):
        return [self.field(purpose) for _ in range(k)]

    def grind(self, bits):
        digest = self.s.finalize("grind")
        seed = hashlib.blake2s(person=PERSONAL)
        seed.update(struct.pack("<Q", len(WORK_DOMAIN)) + WORK_DOMAIN.encode())
        seed.update(digest + struct.pack("<I", bits))
        nonce = 0
        while True:
            hsh = seed.copy()
            hsh.update(struct.pack("<Q", nonce))
            v = struct.unpack("<Q", hsh.digest()[:8])[0]
            lz = 64 - v.bit_length()
            if lz >= bits:
                break
            nonce += 1
        LOG.append(("W", None, WORK_DOMAIN, None, "work", (digest, bits, nonce)))
        self.absorb_slice(struct.pack("<Q", nonce))
        self.grinds += 1
        return nonce


def pinned_vectors():
    # transcript/mod.rs test opening_work_binds_the_nonce_and_difficulty
    t = Transcript("Halo2 BitZ circuit proof v1")
    t.absorb_slice(b"abc")
    n = t.grind(12)
    assert n == 908, n
    # test batched_fields_match_pinned_challenges
    t = Transcript("Halo2 BitZ circuit proof v1")
    t.absorb_fields([struct.pack("<QQ", i, 0) for i in range(513)])
    got = [int.from_bytes(x, "little") for x in t.fields(4)]
    want = [0x25fec0470a92680735a130244b04c994, 0x0388a43f177b8592980d36c734299c5a,
            0x05ed47c58794b6efe76ee3c3c5f19edb, 0x9a0e449257810b53a64ec3754c65456e]
    assert got == want, [hex(g) for g in got]
    print("pinned vectors of transcript/mod.rs reproduced: nonce 908; 4 challenges after 513 fields")


def rnd_fields(k):
    return [os.urandom(16) for _ in range(k)]


def opening_schedule(seed_rng):
    """BEEP opening of the Recovery stand-in Policy::new(15,[6,8],18,3,30100,Some([14,10])),
    following prove_or_verify line by line (unsalted variant: no salts absorbed)."""
    random.seed(seed_rng)
    packed_log = 15
    levels = [dict(lanes_log=4, fold_samples=[6, 6, 5, 5], queries=37, positions=1 << 17,
                   fold_work=17, batch_work=13),
              dict(lanes_log=3, fold_samples=[5, 5, 5], queries=28, positions=1 << 16,
                   fold_work=16, batch_work=9)]
    query_work = 18
    BINDING_SAMPLES = 2
    next_binding_samples = 2
    root = os.urandom(32)
    mixer_seed = os.urandom(32)
    frame = bytes([0xcf, 18, 4, 0x76, 3, 0x38])
    data_words = 30100

    roles = []  # (role, count) in order of drawing

    def bind_policy(t):
        t.absorb_slice(root)
        t.absorb_slice(frame)
        t.absorb_slice(struct.pack("<Q", data_words))
        t.absorb_slice(mixer_seed)

    # mixer digest (compact_mask.rs visit): domain("Halo2 BEEP compact mixer v1") || seed
    mx = Tracked("Halo2 BEEP compact mixer v1", "mixer")
    mx.update(mixer_seed)
    xof(mx.finalize("mixer"), 64)

    # binding points (Policy::binding_points)
    tb = Transcript("Halo2 BEEP witness binding v1", "binding")
    bind_policy(tb)
    tb.fields(BINDING_SAMPLES, "header-binding-point")
    roles.append(("header binding points", 2))

    t = Transcript("Halo2 BEEP opening v1", "opening")
    bind_policy(t)
    t.absorb_slice(os.urandom(32))            # binding.values (2 fields, one slice of 32 bytes)
    t.absorb_slice(os.urandom(32))            # context
    t.absorb_fields(rnd_fields(1 << packed_log))  # weights
    t.absorb_slice(os.urandom(16))            # target
    t.grind(levels[0]["batch_work"])
    t.fields(BINDING_SAMPLES + 1, "batching")
    roles.append(("batching scalars (header)", 3))
    log = packed_log
    raw_draws = []
    for li, L in enumerate(levels):
        for f in range(L["lanes_log"]):
            log -= 1
            k = L["fold_samples"][f]
            t.fields(k, "deep-point")
            roles.append(("DEEP points", k))
            t.absorb_fields(rnd_fields(2 * k))    # deep evaluations
            t.absorb_fields(rnd_fields(2))        # polynomial
            t.grind(L["fold_work"])
            t.field("fold-challenge")
            roles.append(("fold challenge", 1))
            t.grind(L["batch_work"])
            t.fields(k + 1, "batching")
            roles.append(("batching scalars (fold)", k + 1))
        final = li + 1 == len(levels)
        if final:
            t.absorb_fields(rnd_fields(1 << log))  # final message
        else:
            t.absorb_slice(os.urandom(32))         # new root (framed_bytes)
            t.fields(next_binding_samples, "pin-point")
            roles.append(("level-1 pin points", next_binding_samples))
            t.absorb_fields(rnd_fields(next_binding_samples))
        t.grind(query_work)
        idx = set()
        draws = 0
        while len(idx) < L["queries"]:
            v = int.from_bytes(t.field("position-draw"), "little")
            idx.add((v & ((1 << 64) - 1)) & (L["positions"] - 1))
            draws += 1
        raw_draws.append(draws)
        roles.append(("position draws (level %d)" % li, draws))
        width = 1 << L["lanes_log"]
        t.absorb_fields(rnd_fields(L["queries"] * width))   # opened rows (full rows absorbed)
        for _ in range(random.randint(12, 434)):            # siblings (framed_bytes each)
            t.absorb_slice(os.urandom(32))
        if final:
            break
        t.grind(levels[li + 1]["batch_work"])
        t.fields(1 + next_binding_samples + L["queries"], "batching")
        roles.append(("batching scalars (level switch)", 1 + next_binding_samples + L["queries"]))
    return t, tb, roles, raw_draws


def main():
    pinned_vectors()
    LOG.clear()
    t, tb, roles, raw = opening_schedule(1)
    H = [e for e in LOG if e[0] == "H"]
    G = [e for e in LOG if e[0] == "G"]
    W = [e for e in LOG if e[0] == "W"]
    # (a) inputs of the personalised hash: (label, length) pairs must be pairwise distinct, and within
    #     one transcript the lengths strictly increase (so the strings are nested proper prefixes).
    keys = [(e[2], e[3]) for e in H]
    assert len(set(keys)) == len(keys)
    for name in ("opening", "binding"):
        ls = [e[3] for e in H if e[1] == name]
        assert all(a < b for a, b in zip(ls, ls[1:])), name
    labels = sorted(set(e[2] for e in H) | {WORK_DOMAIN})
    # labels are length-prefixed: two different labels give strings that differ within the prefix
    pref = [struct.pack("<Q", len(l)) + l.encode() for l in labels]
    for i in range(len(pref)):
        for j in range(len(pref)):
            if i != j:
                assert not pref[i].startswith(pref[j])
    # (b) XOF inputs (digests) pairwise distinct in this run; work inputs distinct
    assert len(set(e[5] for e in G)) == len(G)
    assert len(set(e[5] for e in W)) == len(W)
    sq = sum(1 for e in H if e[1] == "opening" and e[4] != "grind")
    gr = sum(1 for e in H if e[1] == "opening" and e[4] == "grind")
    print("labels:", labels)
    print("opening transcript: squeezes =", sq, " grinds =", gr, " raw position draws =", raw)
    print("binding transcript: squeezes =", tb.squeezes)
    tot = {}
    for r, c in roles:
        key = r.split(" (")[0] if not r.startswith("position") else r
        tot[key] = tot.get(key, 0) + c
    for k, v in tot.items():
        print("   %-34s %d" % (k, v))
    field_challenges = sum(v for k, v in tot.items() if not k.startswith("position"))
    print("field challenges of H-ind (binding 2 + DEEP + pins + fold + batching):", field_challenges)
    print("minimum squeezes in the opening transcript (no duplicate position draws):",
          field_challenges - 2 + 37 + 28)
    print("hash inputs logged: H =", len(H), " G(xof) =", len(G), " work-accepting =", len(W))
    print("all H inputs pairwise distinct strings; lengths strictly increasing per transcript: OK")
    # several more runs to exercise the variable-length position loop
    for s in range(2, 6):
        LOG.clear()
        t, tb, roles, raw = opening_schedule(s)
        H = [e for e in LOG if e[0] == "H"]
        keys = [(e[2], e[3]) for e in H]
        assert len(set(keys)) == len(keys)
        ls = [e[3] for e in H if e[1] == "opening"]
        assert all(a < b for a, b in zip(ls, ls[1:]))
        print("run", s, "raw draws", raw, "opening finalisations", len(ls))


if __name__ == "__main__":
    main()
