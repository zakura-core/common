# EXH-G3 (t100-gp.md, section 6).  NOT RUN by its author (shell access was unavailable when it was written).
# Run:  cd /home/user/common/crates/hinoki/formal/experiments/models/l1/lab/gc && python3 <this file>
# (it imports that directory's gf.py: GF(2^128), W[b][c] = W_b(x^c), Wv(b, y)).
#
# Statement checked.  Level-6 class points:
#   row classes   c = y >> 6  (c = 1..1023):  (a, b) = (W_6(y), W_7(y)),      a in A_Y = W_6(F_2^16), dim 10
#   octet classes c'= P >> 6  (c'= 1..255):   (a, b) = (W_9(8P), W_10(8P)),   a in A_P = W_9(8 F_2^14), dim 8
# b = a(a+1)/n_Y for rows, b = a(a+1)/n_P for octets.  The class-1 points of the two kinds coincide, (a,b) = (1,0).
# G3: for any three pairwise distinct points with a != 0, det[(a_i, b_i, a_i b_i)] != 0.
# Three points of one kind: Vandermonde (proved).  Mixed, with x = a + 1, theta = n_Y / n_P, q_s(x) = x (x + s):
#   rows x1, x2 = x1 + s and octet x3:   dependent  iff  q_s(x1) = theta   * q_s(x3)     (s in A_Y \ 0)
#   octets x2, x3 = x2 + s and row x1:   dependent  iff  q_s(x2) = theta^-1 * q_s(x1)    (s in A_P \ 0)
# q_s is F_2-linear, so for each s the solutions form an F_2-space, found by elimination.
# Trivial solutions (not triples of distinct nonzero-class points): the single-kind coordinate in {0, 1}
# (x = 1 is a = 0, class 0; x = 0 is class 1, and then the pair contains the coinciding class-1 point), or a member
# of the pair equal to 1 (class 0).
import sys
from gf import *

BY = [W[6][c] for c in range(6, 16)]          # basis of A_Y
BP = [W[9][c + 3] for c in range(6, 14)]      # basis of A_P
assert BY[0] == 1 and BP[0] == 1
nY = mul(W[6][7], W[6][7] ^ 1)
nP = mul(W[9][10], W[9][10] ^ 1)
inY, inP = inv(nY), inv(nP)
# sanity: W_7 = W_6 (W_6 + 1) / n_Y and W_10 = W_9 (W_9 + 1) / n_P (both sides F_2-linear: check on bases and sums)
import random
random.seed(1)
for t in range(200):
    y = random.randrange(1 << 16); P = random.randrange(1 << 14)
    a = Wv(6, y); assert Wv(7, y) == mul(mul(a, a ^ 1), inY)
    a = Wv(9, 8 * P); assert Wv(10, 8 * P) == mul(mul(a, a ^ 1), inP)
theta = mul(nY, inP)
thinv = mul(nP, inY)

def span(basis):
    out = [0]
    for v in basis:
        out += [u ^ v for u in out]
    return out

def kernel(vecs):
    """vecs: list of field elements; returns list of index masks m with xor of vecs[i], i in m, equal to 0 (a basis)."""
    piv = {}
    ker = []
    for i, v in enumerate(vecs):
        m = 1 << i
        while v:
            l = v.bit_length() - 1
            if l in piv:
                pv, pm = piv[l]; v ^= pv; m ^= pm
            else:
                piv[l] = (v, m); break
        if v == 0:
            ker.append(m)
    return ker

def comb(mask, basis, off):
    r = 0
    for i, e in enumerate(basis):
        if (mask >> (off + i)) & 1: r ^= e
    return r

def run(pair_basis, single_basis, coef, name):
    viol = 0; maxdim = 0; cases = 0
    for s in span(pair_basis)[1:]:
        q = lambda x: mul(x, x ^ s)
        vecs = [q(e) for e in pair_basis] + [mul(coef, q(f)) for f in single_basis]
        ker = kernel(vecs)
        maxdim = max(maxdim, len(ker))
        if len(ker) > 12:
            print(name, "kernel too large at s =", hex(s)); sys.exit(1)
        for m in span(ker)[1:]:
            cases += 1
            xp = comb(m, pair_basis, 0)                 # one member of the pair; the other is xp ^ s
            xs = comb(m, single_basis, len(pair_basis))  # the point of the other kind
            assert mul(xp, xp ^ s) == mul(coef, mul(xs, xs ^ s))
            trivial = xs in (0, 1) or xp == 1 or (xp ^ s) == 1
            if not trivial:
                viol += 1
                if viol <= 20: print(name, "VIOLATION s=%x pair=%x,%x single=%x" % (s, xp, xp ^ s, xs))
    print("%s: %d values of s, max kernel dim %d, %d nonzero kernel elements, violations %d"
          % (name, len(span(pair_basis)) - 1, maxdim, cases, viol))
    return viol

v1 = run(BY, BP, theta, "two row classes + one octet class")
v2 = run(BP, BY, thinv, "two octet classes + one row class")
print("EXH-G3", "HOLDS" if v1 + v2 == 0 else "FAILS")
