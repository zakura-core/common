from rgf import *
import itertools, sys
# ---- EXH-W: for b=1..7, kernel of (y,P) -> W_b(y)+W_{b+3}(8P) on F_2^16 x F_2^14
for b in range(1, 8):
    vecs = [Wall(1 << i)[b] for i in range(16)] + [Wall(8 << i)[b + 3] for i in range(14)]
    rk, ker = rank_f2(vecs)
    # expected kernel: y bits < b, P bits < b, and (y=2^b, P=2^b)
    exp = set([1 << i for i in range(b)] + [1 << (16 + i) for i in range(b)])
    # span check: every kernel vector must lie in span(exp ∪ {2^b + 2^(16+b)})
    span_rk, _ = rank_f2(list(exp) + [(1 << b) | (1 << (16 + b))])
    tot_rk, _ = rank_f2(list(exp) + [(1 << b) | (1 << (16 + b))] + ker)
    print("EXH-W b=%d: rank %d (expect %d), kernel dim %d, kernel inside expected: %s" %
          (b, rk, 29 - 2 * b, len(ker), tot_rk == span_rk and len(ker) == 2 * b + 1))
# ---- EXH-K joint b=5,6,7
vecs = []
for i in range(16):
    w = Wall(1 << i); vecs.append(w[5] | (w[6] << 128) | (w[7] << 256))
for i in range(14):
    w = Wall(8 << i); vecs.append(w[8] | (w[9] << 128) | (w[10] << 256))
rk, ker = rank_f2(vecs); print("EXH-K rank", rk, "kernel dim", len(ker))
# ---- EXH-G3
W6_128 = Wall(128)[6]; nY = mul(W6_128, W6_128 ^ 1)
W9_1024 = Wall(1024)[9]; nP = mul(W9_1024, W9_1024 ^ 1)
# check b = a(a+1)/n on samples
import random; random.seed(7)
for _ in range(50):
    y = random.randrange(1 << 16); w = Wall(y); assert mul(w[7], nY) == mul(w[6], w[6] ^ 1)
    P = random.randrange(1 << 14); w = Wall(8 * P); assert mul(w[10], nP) == mul(w[9], w[9] ^ 1)
AY = [Wall(64 << i)[6] for i in range(10)]   # basis of A_Y (classes y>>6), AY[0]=1
AP = [Wall(8 * (64 << i))[9] for i in range(8)]  # basis of A_P (classes P>>6), AP[0]=1
assert AY[0] == 1 and AP[0] == 1
theta = mul(nY, inv(nP)); thinv = inv(theta)
def elem(basis, c):
    r = 0; i = 0
    while c:
        if c & 1: r ^= basis[i]
        c >>= 1; i += 1
    return r
def q(s, x): return mul(x, x ^ s)
bad = []
def check(B1, B2, th, tag):
    # two points x1, x1+s in span(B1) (same kind), one point x3 in span(B2); dependence iff q_s(x1) = th*q_s(x3)
    n1 = len(B1); n2 = len(B2); maxker = 0
    for sc in range(1, 1 << n1):
        s = elem(B1, sc)
        vecs = [q(s, B1[i]) for i in range(n1)] + [mul(th, q(s, B2[i])) for i in range(n2)]
        rk, ker = rank_f2(vecs)
        maxker = max(maxker, len(ker))
        # enumerate kernel
        for m in range(1, 1 << len(ker)):
            c = 0
            for i in range(len(ker)):
                if m >> i & 1: c ^= ker[i]
            c1 = c & ((1 << n1) - 1); c3 = c >> n1
            x1 = elem(B1, c1); x3 = elem(B2, c3); x2 = x1 ^ s
            # class 0 <-> x = 1 (a=0); class 1 <-> x = 0 (a=1), shared by both kinds
            if x1 == 1 or x2 == 1 or x3 == 1: continue      # a class-0 point: excluded
            if x3 == 0 and (x1 == 0 or x2 == 0): continue    # same class vector (class 1)
            bad.append((tag, sc, c1, c3))
    return maxker
mk1 = check(AY, AP, theta, "rows,rows,octet")
mk2 = check(AP, AY, thinv, "octets,octets,row")
print("EXH-G3: max kernel dims", mk1, mk2, "nontrivial dependent mixed triples:", len(bad))
for t in bad[:20]: print("  ", t)
# direct determinant spot check of the reduction, and of pure triples
def cls_vec(kind, cl):
    if kind == 0: w = Wall(cl << 6); a, b = w[6], w[7]
    else: w = Wall(8 * (cl << 6)); a, b = w[9], w[10]
    return (a, b, mul(a, b))
def det3(r):
    (a, b, c), (d, e, f), (g, h, i) = r
    return mul(a, mul(e, i) ^ mul(f, h)) ^ mul(b, mul(d, i) ^ mul(f, g)) ^ mul(c, mul(d, h) ^ mul(e, g))
nz = 0; tot = 0
for _ in range(20000):
    pts = set()
    while len(pts) < 3:
        k = random.randrange(2)
        cl = random.randrange(1, 1024) if k == 0 else random.randrange(2, 256)
        pts.add((k, cl))
    d = det3([cls_vec(k, c) for k, c in pts]); tot += 1; nz += d != 0
print("direct 3x3 determinants on random distinct nonzero-class triples: %d of %d nonzero" % (nz, tot))
# exhaustive direct check on a sub-range: all triples with rows classes 1..40 and octet classes 2..40
import itertools
V = [(0, c) for c in range(1, 41)] + [(1, c) for c in range(2, 41)]
CV = {p: cls_vec(*p) for p in V}
z = 0; n = 0
for tr in itertools.combinations(V, 3):
    n += 1
    if det3([CV[p] for p in tr]) == 0: z += 1
print("direct exhaustive on %d low triples: %d zero determinants" % (n, z))
