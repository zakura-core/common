from rgf import *
import itertools, sys, json
def cvec(y, n=256): return basis_at(8, y)[:n]
def bvec(P, n=256):
    w = Wall(8 * P)
    out = [1]
    for i in range(8):
        out += [mul(o, w[3 + i]) for o in out]
    return out[:n]
# check b against basis_at(11, 8P)[8k]
B = basis_at(11, 8 * 77)
assert all(B[8 * k] == bvec(77)[k] for k in range(256))
assert bvec(0) == cvec(0) and bvec(1) == cvec(1)
def det(M):
    M = [r[:] for r in M]; n = len(M); d = 1
    for c in range(n):
        p = next((i for i in range(c, n) if M[i][c]), None)
        if p is None: return 0
        M[c], M[p] = M[p], M[c]
        d = mul(d, M[c][c]); iv = inv(M[c][c])
        for i in range(c + 1, n):
            if M[i][c]:
                f = mul(M[i][c], iv); M[i] = [x ^ mul(f, y) for x, y in zip(M[i], M[c])]
    return d
# ---- Theta_c for c=1..5 (c=6,7 in C): b(P) = sum_{y in shell} Theta[P][y] c(y) on all 256 coords
res = {}
for c in range(1, 6):
    lo, hi = 1 << c, 1 << (c + 1); n = hi - lo
    # c(y), y in shell, restricted to coords [lo,hi): matrix C[y][k]; b(P) restricted likewise
    Cm = [cvec(y, hi)[lo:hi] for y in range(lo, hi)]
    Ci = matinv(Cm)   # Ci such that Ci*Cm = I  -> coordinates: v = sum_y t_y Cm[y] => t = v*Ci
    Theta = []
    ok = True
    for P in range(lo, hi):
        bv = bvec(P, 256)
        t = [0] * n
        for k in range(n):
            if bv[lo + k]:
                for y in range(n):
                    t[y] ^= mul(bv[lo + k], Ci[k][y])
        # verify on all 256 coordinates
        acc = [0] * 256
        for y in range(n):
            cv = cvec(lo + y)
            for k in range(256): acc[k] ^= mul(t[y], cv[k])
        if acc != bv: ok = False
        Theta.append(t)
    zeros = sum(1 for r in Theta for x in r if x == 0)
    Ti = matinv(Theta); zi = sum(1 for r in Ti for x in r if x == 0)
    print("Theta_%d: expansion on 256 coords ok=%s, zero entries %d, zero entries of inverse %d" % (c, ok, zeros, zi), flush=True)
    res[c] = Theta
    if c <= 3:
        bad = 0; tot = 0
        for k in range(1, n + 1):
            for R in itertools.combinations(range(n), k):
                for Cc in itertools.combinations(range(n), k):
                    tot += 1
                    if det([[Theta[r][cc] for cc in Cc] for r in R]) == 0: bad += 1
        print("  all minors of Theta_%d: %d of %d zero" % (c, bad, tot), flush=True)
# ---- N: combos of c(y), y<32, vanishing on K (supported on coords 16..19); MDS on [16,32)
C32 = [cvec(y, 32) for y in range(32)]
C32i = matinv(C32)   # e_k = sum_y C32i[k][y] c(y)
Nb = [C32i[k] for k in range(16, 20)]
supp = sorted({y for r in Nb for y in range(32) if r[y]})
print("N: support of the 4 basis vectors:", supp)
bad = 0; tot = 0
for cols in itertools.combinations(range(16, 32), 4):
    tot += 1
    if det([[r[y] for y in cols] for r in Nb]) == 0: bad += 1
print("EXH-N: 4x4 minors of N on [16,32): %d of %d zero" % (bad, tot))
# the b-version: combos of b(P), P<32 vanishing on K
B32 = [bvec(P, 32) for P in range(32)]; B32i = matinv(B32)
Nb2 = [B32i[k] for k in range(16, 20)]
print("N_b support:", sorted({y for r in Nb2 for y in range(32) if r[y]}))
bad = 0
for cols in itertools.combinations(range(16, 32), 4):
    if det([[r[y] for y in cols] for r in Nb2]) == 0: bad += 1
print("Lemma 7.1 input: 4x4 minors of N_b on [16,32): %d of 1820 zero" % bad)
# ---- EXH-M (dead note Lemma Y): M_s = (X_j(y)), j<2^s, y in shell s; all entries of inverse nonzero, s=1..6
for s in range(1, 7):
    lo = 1 << s
    Ms = [[basis_at(s, y)[j] for y in range(lo, 2 * lo)] for j in range(lo)]
    Mi = matinv(Ms)
    print("EXH-M s=%d: zero entries of M_s^-1: %d of %d" % (s, sum(1 for r in Mi for x in r if x == 0), lo * lo), flush=True)
