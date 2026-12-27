# Reviewer's own GF(2^128) (x^128 = x^7+x^2+x+1, as binary_field.rs reduce: 0x87) and novel basis
# (commitment.rs NovelBasis::new / scaled_at). Written from the Rust source for this review.
M128 = (1 << 128) - 1
def mul(a, b):
    r = 0
    while b:
        if b & 1: r ^= a
        b >>= 1
        a <<= 1
    # reduce
    for i in range(r.bit_length() - 1, 127, -1):
        if (r >> i) & 1:
            r ^= (1 << i) ^ (0x87 << (i - 128))
    return r
def inv(a):
    # a^(2^128-2)
    r = 1; e = (1 << 128) - 2; b = a
    while e:
        if e & 1: r = mul(r, b)
        b = mul(b, b); e >>= 1
    return r
LOG = 17
NORM = []
for i in range(LOG):
    v = 1 << i
    for n in NORM:
        v = mul(v, v ^ n)
    NORM.append(v)
INV = [inv(n) for n in NORM]
def Wall(point, log=LOG):
    """returns [W_0(point), ..., W_{log-1}(point)] normalised subspace polys"""
    out = []; value = point
    for i in range(log):
        out.append(mul(value, INV[i]))
        value = mul(value, value ^ NORM[i])
    return out
def basis_at(log, point):
    out = [1]; value = point
    for i in range(log):
        nrm = mul(value, INV[i])
        out += [mul(o, nrm) for o in out]
        value = mul(value, value ^ NORM[i])
    return out
def rank_f2(vecs):
    """rank of list of ints over F_2; returns rank and kernel basis (as index-combination ints)"""
    piv = {}  # leading bit -> (vec, combo)
    ker = []
    for idx, v in enumerate(vecs):
        c = 1 << idx
        while v:
            h = v.bit_length() - 1
            if h in piv:
                pv, pc = piv[h]; v ^= pv; c ^= pc
            else:
                piv[h] = (v, c); break
        if v == 0: ker.append(c)
    return len(piv), ker
# linear algebra over GF(2^128)
def solve_rank(rows):
    """Gaussian elimination; returns rank"""
    rows = [r[:] for r in rows]; rk = 0; ncol = len(rows[0]) if rows else 0
    for c in range(ncol):
        p = None
        for i in range(rk, len(rows)):
            if rows[i][c]: p = i; break
        if p is None: continue
        rows[rk], rows[p] = rows[p], rows[rk]
        iv = inv(rows[rk][c])
        rows[rk] = [mul(iv, x) for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c]:
                f = rows[i][c]
                rows[i] = [x ^ mul(f, y) for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk
def matinv(A):
    n = len(A)
    M = [A[i][:] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(i for i in range(c, n) if M[i][c])
        M[c], M[p] = M[p], M[c]
        iv = inv(M[c][c]); M[c] = [mul(iv, x) for x in M[c]]
        for i in range(n):
            if i != c and M[i][c]:
                f = M[i][c]; M[i] = [x ^ mul(f, y) for x, y in zip(M[i], M[c])]
    return [r[n:] for r in M]
if __name__ == "__main__":
    # sanity: (F4) on some points, field vector from the crate's test: 2^127 * 2 = 0x87
    assert mul(1 << 127, 2) == 0x87
    import random
    random.seed(1)
    for _ in range(200):
        y = random.randrange(1 << 17); w = Wall(y)
        for b in range(11):
            assert (w[b] == 0) == ((y >> b) == 0), (y, b)
            assert (w[b] == 1) == ((y >> b) == 1), (y, b)
            assert w[b] == Wall((y >> b) << b)[b]
    a = random.getrandbits(128); b = random.getrandbits(128); c = random.getrandbits(128)
    assert mul(a, mul(b, c)) == mul(mul(a, b), c) and mul(a, inv(a)) == 1
    assert mul(a, b ^ c) == mul(a, b) ^ mul(a, c)
    # tensor facts: basis_at(8,y)[k] = prod W_b; b(P)[k] = X_{8k}(8P)
    y = 12345; B = basis_at(11, y); w = Wall(y)
    for k in (0, 1, 5, 77, 1000, 2047):
        p = 1
        for bit in range(11):
            if k >> bit & 1: p = mul(p, w[bit])
        assert p == B[k]
    print("rgf ok; F4 on 200 points, b<=10")
