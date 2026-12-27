# ksbound.py -- Theorem KS (key-switch authorization, N = 2^13) bound per pad count, from the exact tails in
# logs/ksa_match_scan.log and logs/ksa_match_3072.log (log2 values printed rounded to 2 decimals; +0.006 added here).
#  main   : c_K rho + bias * sum_{j=0..9} p_{9-j} Q_j
#  refined: c_K rho + bias * ( sum_{j=0..12} p_{12-j} Q_j + Pr[E_D] p_9 + sum_{j=1..9} p_{9-j} Q_j )
import re, sys
from math import log2, comb
from fractions import Fraction as Fr
ROWS = 8192;  # all level-0 rows (covers repeated query positions)
KGENDUMMY = 0; KGEN = 970 + 424 + 6 + 16 + 6          # generators of T'' plus the 6 scalars
rho = Fr(1, 2**128 - 1)
cK = 7 + 79 * 107 + 18 + 9
PED = Fr(ROWS * (5 * 4 * 80 + 5 * 2 * 80) + 12 * 8192 + 66, 2**128)
bias = 1 + Fr(1, 2**35)
def Q(j): return Fr(1) if j == 0 else min(Fr(1), ROWS * comb(KGEN, j) * rho**j)
def up(e):  # rational >= 2^e
    e += 0.006
    if e >= 0: return Fr(1)
    k = int(-e * 1000); return Fr(1, 1) / Fr(int(2 ** (k / 1000.0) * 10**6), 10**6 + 1) if k < 900000 else Fr(0)
def lg(fr):
    a, b = fr.numerator, fr.denominator
    if a == 0: return float("-inf")
    sa, sb = max(0, a.bit_length() - 64), max(0, b.bit_length() - 64)
    return log2((a >> sa) / (b >> sb)) + sa - sb
tab = {}
for fn in ("logs/ksa_match_scan.log", "logs/ksa_match_3072.log"):
    P = None
    for line in open(fn):
        m = re.match(r"P=(\d+) ", line)
        if m: P = int(m.group(1)); continue
        if P and "p_1<=" in line:
            tab[P] = {int(a): float(b) for a, b in re.findall(r"p_(\d+)<=2\^(-?[\d.]+)", line)}
print("c_K = %d -> 2^%.3f ; Pr[E_D] <= 2^%.3f ; Q_1 = 2^%.3f ; Q_2 = 2^%.3f" % (cK, lg(cK * rho), lg(PED), lg(Q(1)), lg(Q(2))))
for P in sorted(tab):
    p = {0: Fr(1)}; p.update({t: up(v) for t, v in tab[P].items()})
    main = cK * rho + bias * sum(p[9 - j] * Q(j) for j in range(0, 10))
    ref = None
    if 12 in p:
        ref = cK * rho + bias * (sum(p[12 - j] * Q(j) for j in range(0, 13)) + PED * p[9] + sum(p[9 - j] * Q(j) for j in range(1, 10)))
    print("P=%5d  p_9 2^%8.2f  p_12 %s | main 2^%8.3f %s | refined %s" % (P, tab[P][9], ("2^%8.2f" % tab[P][12]) if 12 in tab[P] else "   -   ",
          lg(main), "OK " if main <= Fr(1, 2**100) else "no ", ("2^%8.3f %s" % (lg(ref), "OK" if ref <= Fr(1, 2**100) else "no")) if ref is not None else "-"))
