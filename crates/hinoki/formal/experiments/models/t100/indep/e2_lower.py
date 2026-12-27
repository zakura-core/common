#!/usr/bin/env python3
"""Lower bound on Pr[E_2] from the alias rows 0 and 1 of the level-1 tree (exact rationals).
Event A_P (P = 0, 1): exactly 6 of the 37 level-0 positions lie in octet P (positions [8P, 8P+8)),
the other 31 lie in 31 distinct octets, all >= 32; level-1 row P is unopened; r_1 = 0."""
from fractions import Fraction as Fr
from math import comb, log2
def L(x): return log2(x.numerator) - log2(x.denominator)
N0, N1, q0, q1 = 2**17, 2**16, 37, 28
for n in (5, 6, 7, 8):
    p = Fr(comb(8, n) * comb(N0 - 8, q0 - n), comb(N0, q0))
    print("Pr[exactly %d of Q0 in a fixed octet] = 2^%.3f" % (n, L(p)))
p6 = Fr(comb(8, 6) * comb(N0 - 8, 31), comb(N0, q0))
# exact: the other 31 positions in 31 distinct octets, all octets >= 32 (octets 32..16383: 16352 octets)
octs = 2**14 - 32
good = Fr(comb(octs, 31) * 8**31, comb(N0 - 8, 31))
print("Pr[other 31 in distinct octets >= 32 | 6 in the octet] = %.5f" % float(good))
# level 1: row P unopened and r_1 = 0 (Lemma 7.2 of level1.md: Pr[r_1 >= 1 | Q0] <= 28*41/(2^16-27))
l1 = 1 - Fr(q1, N1) - Fr(28 * 41, N1 - 27)
print("Pr[row unopened and r_1 = 0 | Q0] >= %.5f" % float(l1))
pA = p6 * good * l1
print("Pr[A_P] >= 2^%.3f" % L(pA))
# A_0 and A_1 are disjoint (A_0 forces octet 1 unoccupied or >= 32 ... octet 1 < 32 must be empty)
tot = 2 * pA
# subtract: dead word (independent of positions), challenge events, Theorem R, E_L1
loss = Fr(27597, 10**9) * (1 + Fr(1, 2**38))          # p'_1 <= 2.7597e-5
tot2 = tot * (1 - loss) - Fr(1, 2**90) - Fr(1, 2**99) - Fr(1, 2**114)
print("Pr[E_2] >= 2 Pr[A_P] (1 - p'_1) - 2^-90 - 2^-99 - 2^-114 >= 2^%.3f" % L(tot2))
