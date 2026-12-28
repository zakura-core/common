# Checks the reading of the hash layouts against the repository's own pinned vectors
# (commitment.rs:885-911 merkle_inputs_match_blake2s_256_vectors) and the pairwise
# distinctness of the BLAKE2s parameter blocks of every role.
import hashlib, struct, itertools
def node(l, r): return hashlib.blake2s(l + r, person=b"HinokiN1").digest()
def salted_leaf(salt, row_bytes): return hashlib.blake2s(salt + row_bytes, person=b"HinokiA1").digest()
def bound_leaf(pos, row_bytes):  # hybrid diff: position_tag = u64 LE || 24 zero bytes, personal HinokiB1
    return hashlib.blake2s(struct.pack("<Q", pos) + bytes(24) + row_bytes, person=b"HinokiB1").digest()
left = bytes(range(32)); right = bytes(range(32, 64))
exp_node = bytes([85,121,215,88,248,205,31,29,248,45,239,177,237,27,108,220,208,40,241,34,150,58,95,245,69,115,162,1,179,254,77,136])
assert node(left, right) == exp_node, "node vector"
salt = bytes(range(32)); row = bytes(range(32, 64))   # two 16-byte fields, F::from_bytes little-endian identity on bytes
exp_leaf = bytes([231,206,191,156,40,68,126,228,152,96,44,117,80,105,234,164,159,73,112,149,244,49,108,187,37,56,11,69,169,223,88,81])
assert salted_leaf(salt, row) == exp_leaf, "salted leaf vector"
print("repo vectors reproduced with hashlib: node = BLAKE2s-256(person=HinokiN1)(L||R); salted leaf = BLAKE2s-256(person=HinokiA1)(salt||row)")
# same 64-byte payload under the three personalisations: distinct digests
p = bytes(range(64))
ds = {t: hashlib.blake2s(p, person=t).digest() for t in [b"HinokiN1", b"HinokiA1", b"HinokiB1", b"HinokiS1", b"HinokiL1"]}
assert len(set(ds.values())) == 5
# BLAKE2s parameter block (RFC 7693 2.5 / BLAKE2 spec table): 32 bytes
def pblock(digest=32, key=0, fanout=1, depth=1, leaf=0, node_offset=0, node_depth=0, inner=0, salt=bytes(8), person=bytes(8)):
    return bytes([digest, key, fanout, depth]) + struct.pack("<I", leaf) + node_offset.to_bytes(6, "little") + bytes([node_depth, inner]) + salt + person
U = 0xffff << 32
roles = {
 "tree node (HinokiN1)":            pblock(person=b"HinokiN1"),
 "salted leaf (HinokiA1)":          pblock(person=b"HinokiA1"),
 "bound leaf (HinokiB1) [P_h]":     pblock(person=b"HinokiB1"),
 "labelled digest (HinokiS1)":      pblock(person=b"HinokiS1"),
 "test leaf (HinokiL1) [cfg(test)]":pblock(person=b"HinokiL1"),
 "keyed XOF root (salts/masks/weights)": pblock(key=32, node_offset=U),
 "unkeyed XOF root (expand)":       pblock(key=0, node_offset=U),
 "device seed (keyed, HinokiS1)":   pblock(key=32, person=b"HinokiS1"),
 "plain BLAKE2s (tests only)":      pblock(),
}
blocks = list(roles.items())
for i in (0, 1, 2**32 - 1):
    blocks.append((f"XOF output block {i}", pblock(fanout=0, depth=0, leaf=32, node_offset=U | i, inner=32)))
for (a, x), (b, y) in itertools.combinations(blocks, 2):
    assert x != y, (a, b)
# XOF output blocks differ from every other role in (fanout, depth) = (0,0) for every index
assert all(v[2:4] != b"\0\0" for v in roles.values())
print("parameter blocks pairwise distinct:", len(blocks), "roles")
# input lengths
for lanes in (8, 16):
    print("lanes", lanes, "salted leaf bytes", 32 + 16 * lanes, "| unsalted-with-tag leaf bytes", 32 + 16 * lanes, "| bare row bytes", 16 * lanes, "| node bytes 64")
# labels used under HinokiS1 (non-test), all distinct => (len||label) prefixes pairwise non-prefix
labels = ["Halo2 BitZ circuit proof v1","Halo2 BitZ Akita reduction v1","Halo2 BitZ ring switch v1","Halo2 BEEP opening v1",
 "Halo2 BEEP witness binding v1","Halo2 BEEP compact mixer v1","Halo2 BitZ opening proof of work v1","zcash/halo2-blake2s-bitz/work/v1",
 "zcash/halo2-hinoki/key/v2","zcash/halo2-bitz/native-pallas-key/v1","zcash/halo2-hinoki/device-seed/v1"]
pre = [struct.pack("<Q", len(l)) + l.encode() for l in labels]
for a, b in itertools.permutations(pre, 2):
    assert not b.startswith(a)
print("HinokiS1 label prefixes: none is a prefix of another:", len(labels), "labels")
# frame flag: bit 5 is free for packed_log in 10..=18
for pl in range(10, 19):
    assert pl & 0xE0 == 0 and (pl | 0xC0) != (pl | 0xE0) and ((pl | 0xE0) & 0x1F) == pl
assert {pl | 0xC0 for pl in range(10, 19)}.isdisjoint({pl | 0xE0 for pl in range(10, 19)})
print("frame byte 0: P values and P_h values disjoint for every admissible packed_log; e.g. 15 ->", hex(15 | 0xC0), hex(15 | 0xE0))
