# gen_tables.py -- certified fixed-point tables for cert_match.c   (unit: 2^-32 bit)
#  L2UP[n] >= 2^32 log2 n >= L2DN[n]  (n = 1..NMAX), exact for powers of two
#  LW[b][j] >= 2^32 log2 W(b,j),  W(b,j) = [x^j]((1+x)^8-1)^b  = number of j-subsets of the 8b words of b
#             blocks that meet every block (exact big integers; -1 marks W = 0)
#  EXPUP[k] >= 2^60 * 2^(-k/1024)   (k = 0..1023)
import sys, struct
from decimal import Decimal, getcontext, ROUND_FLOOR
getcontext().prec = 60
NMAX = 140000; BMAX = 130; U = 1 << 32
LN2 = Decimal(2).ln()
def l2_bounds(n):
    if n & (n - 1) == 0:
        k = (n.bit_length() - 1) * U; return k, k
    v = Decimal(n).ln() / LN2 * U
    f = v.to_integral_value(rounding=ROUND_FLOOR)
    assert Decimal('1e-20') < v - f < 1 - Decimal('1e-20')
    return int(f) + 1, int(f)
up = [0] * (NMAX + 1); dn = [0] * (NMAX + 1)
for n in range(1, NMAX + 1):
    up[n], dn[n] = l2_bounds(n)
# independent integer check (10 fractional bits):  2^floor(dn*1024/U) <= n^1024 <= 2^ceil(up*1024/U)
for n in list(range(1, 5000)) + list(range(5000, NMAX, 97)):
    p = n ** 1024
    lo = (dn[n] * 1024) // U; hi = -((-up[n] * 1024) // U)
    assert (1 << lo) <= p <= (1 << hi), n
def l2up_big(n):
    k = n.bit_length()
    if k <= 17: return up[n]
    s = k - 60 if k > 60 else 0
    top = (n >> s) + (1 if s else 0)          # n <= top * 2^s
    v = Decimal(top).ln() / LN2 * U
    return int(v.to_integral_value(rounding=ROUND_FLOOR)) + 1 + s * U
# W(b, j)
base = [0] + [__import__('math').comb(8, k) for k in range(1, 9)]
W = [[1]]
for b in range(1, BMAX + 1):
    prev = W[-1]; cur = [0] * (8 * b + 1)
    for a, x in enumerate(prev):
        if x:
            for k in range(1, 9): cur[a + k] += x * base[k]
    W.append(cur)
# check: sum_b C(B,b) W(b,j) = C(8B, j)
from math import comb
for B in (3, 17):
    for j in range(0, 8 * B + 1):
        assert sum(comb(B, b) * (W[b][j] if j < len(W[b]) else 0) for b in range(0, B + 1)) == comb(8 * B, j)
JM = 8 * BMAX
with open(sys.argv[1], 'wb') as f:
    f.write(struct.pack('<qq', NMAX, BMAX))
    f.write(struct.pack('<%dq' % (NMAX + 1), *up)); f.write(struct.pack('<%dq' % (NMAX + 1), *dn))
    for b in range(BMAX + 1):
        row = [(l2up_big(W[b][j]) if j < len(W[b]) and W[b][j] > 0 else -1) for j in range(JM + 1)]
        f.write(struct.pack('<%dq' % (JM + 1), *row))
    ex = []
    for k in range(1024):
        v = (Decimal(2) ** (Decimal(-k) / 1024)) * (1 << 60)
        ex.append(int(v.to_integral_value(rounding=ROUND_FLOOR)) + 1)
    f.write(struct.pack('<1024q', *ex))
print("tables written", NMAX, BMAX)
