# Model check of commitment.rs walk/verify (lines 806-877) with a FREE (term) hash:
# node(l, r) = ("N", l, r). For EVERY nonempty sorted set of positions in a tree of height h and
# arbitrary sibling atoms, the term the verifier compares with the root has, for every queried
# position p, the supplied leaf hash at exactly depth h along the path given by the bits of p
# (most significant first: 0 = left, 1 = right). Exhaustive for h = 1..4, random for h = 5..10.
import itertools, random
def walk(positions, height, visit):
    active = list(positions)
    for level in range(height):
        i = 0; parents = []
        while i < len(active):
            p = active[i]
            paired = p & 1 == 0 and i + 1 < len(active) and active[i + 1] == p + 1
            visit(level, p, paired)
            parents.append(p // 2); i += 1 + paired
        active = parents
def sibling_count(positions, height):
    c = [0]
    def v(l, p, paired): c[0] += (not paired)
    walk(positions, height, v); return c[0]
def verify_term(height, positions, hashes, siblings):
    leaves = 1 << height
    if (not positions or len(positions) != len(hashes) or positions[-1] >= leaves
            or not all(a < b for a, b in zip(positions, positions[1:]))
            or len(siblings) != sibling_count(positions, height)):
        return None
    from collections import deque
    inp = deque(hashes); sib = iter(siblings)
    def v(level, p, paired):
        h = inp.popleft()
        s = inp.popleft() if paired else next(sib)
        inp.append(("N", h, s) if p & 1 == 0 else ("N", s, h))
    walk(positions, height, v)
    assert len(inp) == 1 and next(sib, None) is None
    return inp[0]
def descend(term, p, height):
    for b in range(height - 1, -1, -1):
        assert isinstance(term, tuple) and term[0] == "N"
        term = term[1 + ((p >> b) & 1)]
    return term
def check(height, positions):
    hashes = [("LEAF", p) for p in positions]
    sibs = [("SIB", i) for i in range(sibling_count(positions, height))]
    t = verify_term(height, positions, hashes, sibs)
    assert t is not None
    for p, h in zip(positions, hashes):
        assert descend(t, p, height) == h
    # every sibling atom is used exactly once and no leaf atom appears twice
    flat = []
    def rec(x, d):
        if x[0] == "N": rec(x[1], d + 1); rec(x[2], d + 1)
        else: flat.append((x, d))
    rec(t, 0)
    assert sorted(a for a, _ in flat) == sorted(hashes + sibs)
    assert all(d == height for a, d in flat if a[0] == "LEAF")
n = 0
for h in range(1, 5):
    for mask in range(1, 1 << (1 << h)):
        check(h, [i for i in range(1 << h) if mask >> i & 1]); n += 1
random.seed(1)
for h in range(5, 11):
    for _ in range(2000):
        k = random.randint(1, min(64, 1 << h))
        check(h, sorted(random.sample(range(1 << h), k))); n += 1
# pinned shapes
for h, q in [(18, 38), (19, 38), (17, 28), (18, 28), (13, 58), (13, 33)]:
    for _ in range(200):
        check(h, sorted(random.sample(range(1 << h), q))); n += 1
print("multiproof term check passed on", n, "position sets")
# honest tree: verify_term with honest siblings equals the honest root (completeness of the model)
def honest(height, leaves):
    lv = [leaves]
    while len(lv[-1]) > 1: lv.append([("N", lv[-1][i], lv[-1][i+1]) for i in range(0, len(lv[-1]), 2)])
    return lv
for h in range(1, 7):
    for _ in range(300):
        L = [("LEAF", i) for i in range(1 << h)]; lv = honest(h, L)
        pos = sorted(random.sample(range(1 << h), random.randint(1, 1 << h)))
        sib = []
        walk(pos, h, lambda level, p, paired: (None if paired else sib.append(lv[level][p ^ 1])))
        assert verify_term(h, pos, [L[p] for p in pos], sib) == lv[-1][0]
print("honest multiproofs reproduce the honest root")
