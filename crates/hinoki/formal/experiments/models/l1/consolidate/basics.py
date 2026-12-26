# basics.py -- consolidation check of the row facts used in level1.md, with its own GF(2^128) code
# (pure Python; field x^128 = x^7+x^2+x+1 as binary_field.rs l.245-250; novel basis as commitment.rs l.271-300).
import random
MOD = (1 << 128) | 0x87
def mul(a, b):
    r = 0
    while b:
        if b & 1: r ^= a
        b >>= 1; a <<= 1
        if a >> 128: a ^= MOD
    return r
def inv(a):
    r, e = 1, (1 << 128) - 2
    while e:
        if e & 1: r = mul(r, a)
        a = mul(a, a); e >>= 1
    return r
LOG = 11
norm = []
for i in range(LOG):
    v = 1 << i
    for n in norm: v = mul(v, v ^ n)
    norm.append(v)
ninv = [inv(n) for n in norm]
def W(point):                      # (W_0..W_10)(point), normalised subspace polynomials
    out = []; v = point
    for i in range(LOG):
        out.append(mul(v, ninv[i])); v = mul(v, v ^ norm[i])
    return out
def ml(ws):                        # multilinear expansion: index bit i <-> ws[i]
    o = [1]
    for w in ws: o += [mul(x, w) for x in o]
    return o
def c(y): return ml(W(y)[0:8])     # level-1 row y: (X_k(y))_{k<256}
def b(P): return ml(W(8 * P)[3:11])  # level-0 octet P: (X_{8k}(8P))_{k<256}
def a(p): return ml(W(p)[0:3])
# 0. basis.at(11, p) = a(p) (x) b(p>>3) on a = 8k + l'
random.seed(5)
for _ in range(20):
    p = random.randrange(1 << 17); full = ml(W(p)); A = a(p); B = b(p >> 3)
    assert all(full[8 * k + l] == mul(A[l], B[k]) for k in range(256) for l in range(8))
print("tensor form basis.at(11,p) = a(p) (x) b(p>>3): 20 random p ok")
# 1. (F4): W_i(y) depends only on y >> i; 0 iff y>>i = 0; 1 iff y>>i = 1   (sampled y; exhaustive in review/exh.log)
ys = list(range(4096)) + [random.randrange(1 << 17) for _ in range(4000)]
cache = {}
for y in ys:
    w = W(y)
    for i in range(LOG):
        key = (i, y >> i)
        assert cache.setdefault(key, w[i]) == w[i]
        assert (w[i] == 0) == (y >> i == 0) and (w[i] == 1) == (y >> i == 1)
print("(F4) on %d points: ok" % len(ys))
# 2. aliases and shells: b(P) = sum_{y in shell(P)} Theta[P][y] c(y) on all 256 coordinates, all coefficients nonzero, P < 16
def shell(x): 
    if x < 2: return [x]
    s = x.bit_length() - 1; return list(range(1 << s, 2 << s))
assert c(0) == b(0) == [1] + [0] * 255 and c(1) == b(1)
print("aliases c(0) = b(0) = e_0, c(1) = b(1): ok")
def solve(cols, rhs):              # cols: list of vectors; returns coefficients with sum coef*col = rhs, or None
    n = len(cols); rows = len(rhs)
    Mx = [[cols[j][i] for j in range(n)] + [rhs[i]] for i in range(rows)]
    piv = []; r = 0
    for j in range(n):
        pr = next((i for i in range(r, rows) if Mx[i][j]), None)
        if pr is None: return None
        Mx[r], Mx[pr] = Mx[pr], Mx[r]; iv = inv(Mx[r][j]); Mx[r] = [mul(x, iv) for x in Mx[r]]
        for i in range(rows):
            if i != r and Mx[i][j]:
                f = Mx[i][j]; Mx[i] = [x ^ mul(f, y) for x, y in zip(Mx[i], Mx[r])]
        piv.append(j); r += 1
    if any(Mx[i][n] for i in range(r, rows)): return None
    return [Mx[i][n] for i in range(n)]
for P in range(2, 16):
    sh = shell(P); th = solve([c(y) for y in sh], b(P))
    assert th is not None and all(th)
print("b(P) in span c(shell(P)) on all 256 coordinates with all coefficients nonzero, P = 2..15: ok")
# 3. on K = [0,16) u [20,256): the forced example of l1-rank section 5 is a real relation of the exception type:
#    b(2), b(3) (octets of positions 16-19, 24-27) and c(2), c(3) span a 2-dimensional space on K
K = list(range(16)) + list(range(20, 256))
vs = [[v[k] for k in K] for v in (b(2), b(3), c(2), c(3))]
assert solve(vs[2:], vs[0]) is not None and solve(vs[2:], vs[1]) is not None
print("b(2), b(3) in span(c(2), c(3)): ok (shell 1)")
