#!/usr/bin/env python3
"""Small exact checks for r3k-rederive: Lemma P, Lemma T (exhaustive distributions over prime fields),
the minimal-violator statement of the matching lemma (random small bipartite graphs, brute force),
and the scalar identities (I1), (D2), det K_5 over GF(2^128) at random points (own arithmetic)."""
import itertools, random, math
from fractions import Fraction as Fr
random.seed(20261227)
def rank_mod(M, p):
    M = [r[:] for r in M]; rk = 0; n = len(M); m = len(M[0]) if M else 0
    for c in range(m):
        piv = next((i for i in range(rk, n) if M[i][c] % p), None)
        if piv is None: continue
        M[rk], M[piv] = M[piv], M[rk]; inv = pow(M[rk][c], p - 2, p)
        M[rk] = [(x * inv) % p for x in M[rk]]
        for i in range(n):
            if i != rk and M[i][c] % p:
                f = M[i][c]; M[i] = [(a - f * b) % p for a, b in zip(M[i], M[rk])]
        rk += 1
    return rk
tests = viol = tight = 0
# Lemma P: m uniform on F^k (r = 1/p) and on (F\{0})^k (r = 1/(p-1))
for p, k, allW in ((2, 2, True), (2, 3, True), (3, 2, True), (3, 3, False), (5, 2, False), (5, 3, False), (7, 2, False), (2, 4, False)):
    Ws = itertools.product(range(p), repeat=k * k) if allW else (tuple(random.randrange(p) for _ in range(k * k)) for _ in range(60))
    for Wf in Ws:
        W = [list(Wf[i * k:(i + 1) * k]) for i in range(k)]
        for nz in (False, True):
            if nz and p == 2: continue
            vals = range(1, p) if nz else range(p)
            r = Fr(1, len(vals)); cnt = [0] * (k + 1); tot = 0
            for m in itertools.product(vals, repeat=k):
                M = [[(W[i][j] + (m[i] if i == j else 0)) % p for j in range(k)] for i in range(k)]
                cnt[k - rank_mod(M, p)] += 1; tot += 1
            for d in range(k + 1):
                pr = Fr(sum(cnt[d:]), tot); bd = math.comb(k, d) * r ** d
                tests += 1; viol += pr > bd; tight += pr == bd and d > 0
print(f"Lemma P: {tests} inequalities, violations {viol}, equalities (d>0) {tight}")
# Lemma T: rows v_i = w_i(m_1..m_{i-1}) + m_i u_i, u_i = e_i modulo R = 0 in F^k x extra coordinates
tests2 = viol2 = 0
for p, k in ((2, 2), (2, 3), (3, 2), (3, 3), (5, 2)):
    for trial in range(80):
        ncol = k + random.randrange(0, 2)
        tables = [dict() for _ in range(k)]
        def w(i, prefix):
            if prefix not in tables[i]: tables[i][prefix] = [random.randrange(p) for _ in range(ncol)]
            return tables[i][prefix]
        cnt = [0] * (k + 1); tot = 0
        for m in itertools.product(range(p), repeat=k):
            rows = []
            for i in range(k):
                row = w(i, m[:i])[:]; row[i] = (row[i] + m[i]) % p; rows.append(row)
            # rank of the L-image: L = projection on the first k coordinates (L u_i = e_i)
            cnt[k - rank_mod([r_[:k] for r_ in rows], p)] += 1; tot += 1
        for d in range(k + 1):
            tests2 += 1; viol2 += Fr(sum(cnt[d:]), tot) > math.comb(k, d) * Fr(1, p) ** d
print(f"Lemma T (adaptive w_i): {tests2} inequalities, violations {viol2}")
# minimal Hall violators
def max_matching(adj, nl, nr):
    mr = [-1] * nr
    def aug(u, seen):
        for v in adj[u]:
            if v in seen: continue
            seen.add(v)
            if mr[v] < 0 or aug(mr[v], seen): mr[v] = u; return True
        return False
    return sum(aug(u, set()) for u in range(nl))
g = bad = 0
for trial in range(4000):
    nl = random.randrange(1, 8); nr = random.randrange(1, 8)
    adj = [sorted(set(random.randrange(nr) for _ in range(random.randrange(0, 4)))) for _ in range(nl)]
    defi = nl - max_matching(adj, nl, nr)
    for t in range(1, defi + 1):
        found = False
        for mask in range(1, 1 << nl):
            S = [u for u in range(nl) if mask >> u & 1]
            NS = set(v for u in S for v in adj[u])
            if len(NS) == len(S) - t and all(sum(v in adj[u] for u in S) >= 2 for v in NS): found = True; break
        g += 1; bad += not found
    # converse: no S with |N(S)| <= |S| - (defi+1)
    for mask in range(1, 1 << nl):
        S = [u for u in range(nl) if mask >> u & 1]
        if len(set(v for u in S for v in adj[u])) <= len(S) - defi - 1: bad += 1
print(f"matching: deficiency >= t implies a set S with |N(S)| = |S| - t and every vertex of N(S) with >= 2 neighbours in S: {g} cases, failures {bad}")
# GF(2^128) identities
MOD = (1 << 128) | 0x87
def mul(a, b):
    r = 0
    while b:
        if b & 1: r ^= a
        b >>= 1; a <<= 1
        if a >> 128: a ^= MOD
    return r
def inv(a):
    r = 1; e = (1 << 128) - 2
    while e:
        if e & 1: r = mul(r, a)
        a = mul(a, a); e >>= 1
    return r
rnd = lambda: random.getrandbits(128)
n1 = mul(2, 3)  # W_1(2) = 2*(2+1): normalizer of S_1; X_2(z) = z(z+1)/n1
X2 = lambda z: mul(mul(z, z ^ 1), inv(n1))
ok = True; nz = 0
for _ in range(50):
    x, rho, z, zp = rnd(), rnd(), rnd(), rnd()
    lhs = mul(1 ^ x ^ mul(x, rho), mul(1 ^ x, rho) ^ x)
    A = rho ^ mul(mul(x, 1 ^ x), mul(1 ^ rho, 1 ^ rho))
    ok &= lhs == A                                              # (I1) scalar identity
    B = lambda t: mul(1 ^ t, 1 ^ t)
    ok &= (mul(z, B(zp)) ^ mul(zp, B(z))) == mul(z ^ zp, 1 ^ mul(z, zp))   # det K_f = (z+z')(1+zz')
    x5, x6 = rnd(), rnd(); zs = [rnd() for _ in range(3)]
    def col(t, first):
        r6 = X2(t); D = x6 ^ mul(1 ^ x6, r6); Bt = B(t); At = t ^ mul(mul(x5, 1 ^ x5), Bt)
        return [mul(At if first == 'A' else t, D), mul(Bt, D), mul(1 ^ r6, At)]
    def det3(M):
        d = 0
        for i in range(3):
            j, k = (i + 1) % 3, (i + 2) % 3
            d ^= mul(M[0][i], mul(M[1][j], M[2][k]) ^ mul(M[1][k], M[2][j]))
        return d
    dz = det3(list(zip(*[col(t, 'z') for t in zs]))); dA = det3(list(zip(*[col(t, 'A') for t in zs])))
    ok &= dz == dA; nz += dz != 0
print(f"GF(2^128): (I1) coefficient identity, det K_f = (z+z')(1+zz'), det[zD;BD;(1+rho6)A] = det[AD;BD;(1+rho6)A] at 50 random points: {'all hold' if ok else 'FAIL'}; (D3) determinant nonzero at {nz} of 50 points")
