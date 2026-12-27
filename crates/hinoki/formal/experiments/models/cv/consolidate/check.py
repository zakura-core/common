#!/usr/bin/env python3
"""Consolidation re-checks of the numbers quoted in clearview.md (exact rationals / mpmath-free)."""
from fractions import Fraction as Fr
from math import comb, log2
def lg(x): return log2(x.numerator) - log2(x.denominator) if isinstance(x, Fr) else log2(x)
# 1. dominant term of the matching tail p_t (cv-rank section 4): C(1936,t) (966/3048)^(16t)
for t in (1, 7):
    print("dead-word term t=%d: 2^%.4f" % (t, lg(Fr(comb(1936, t)) * Fr(966, 3048) ** (16 * t))))
# 2. Theorem SZ' bound (D+1)/(2^128-1), D from the review (recomputed there)
for name, D in (("2^13", 216676), ("2^16", 1828066), ("2^17", 3678448)):
    print("SZ' N=%s: 2^%.2f" % (name, lg(Fr(D + 1, 2**128 - 1))))
# note-level (rounded-up) D of cv-geoms
for name, D in (("2^13", 216750), ("2^16", 1828146), ("2^17", 3678532)):
    print("SZ (cv-geoms D) N=%s: 2^%.2f" % (name, lg(Fr(D, 2**128 - 1))))
# 3. Theorem CV-rank challenge constants, d=1 and d=7
for d, pd in ((1, -15.5741), (7, -121.5442)):
    c = 24305 + 2508 + 443 * (352 + d) + 1437
    ch = Fr(c, 2**128 - 1) + Fr(13, 2**128)
    tot = float(ch) + (1 + 2**-37.5) * 2**pd
    print("CV-rank d=%d: constant %d, challenge part 2^%.3f, total 2^%.3f" % (d, c, lg(ch), log2(tot)))
# 4. non-general positions (review 3.2): exact, positions = uniform subsets without repeats
def p_hit(rows, q, bad):  # P[a uniform q-subset of rows meets a set of size bad]
    return 1 - Fr(comb(rows - bad, q), comb(rows, q))
for name, r0, q0, r1, q1 in (("2^13", 2**13, 58, 2**13, 33), ("2^16", 2**18, 38, 2**17, 28), ("2^17", 2**19, 38, 2**18, 28)):
    a = p_hit(r0, q0, 8) * p_hit(r1, q1, 1)          # some level-0 position < 8 and level-1 position 0
    print("non-general N=%s: one event 2^%.2f, union bound of the two 2^%.2f" % (name, lg(a), lg(2 * a)))
# 5. Fiat-Shamir probability that all seven fold challenges are Boolean (x_0 uniform on F\{0}: only 1)
p = Fr(1, 2**128 - 1) * Fr(2, 2**128) ** 6
print("all 7 folds Boolean: 2^%.1f" % lg(p))
print("with level-0 position 0 at N=2^16: 2^%.1f" % lg(p * p_hit(2**18, 38, 1)))
# 6. field coins of one opening at N=2^16 (f = 6,6,6,5,5,5,5): binding 2, first batch 3, per fold f_k DEEP + x_k + ... 
f = [6, 6, 6, 5, 5, 5, 5]
print("coins: 2 + 3 + (2*38+14) + 2 + 41 =", 2 + 3 + (2 * 38 + 14) + 2 + 41, "; sum f_k =", sum(f))
# 7. view rows
print("rows 2^16:", 2 + 2 * sum(f) + 14 + 2 + 38 * 16 + 512 + 28 * 8)
f17 = [6, 6, 6, 6, 6, 5, 5]; print("rows 2^17:", 2 + 2 * sum(f17) + 14 + 2 + 38 * 16 + 1024 + 28 * 8)
f13 = [5] * 7; print("rows 2^13:", 2 + 2 * sum(f13) + 14 + 2 + 58 * 16 + 64 + 33 * 8)
# 8. k* and n-k* per geometry (cv-geoms 3.1): Z = first_block/128 - 24
for tag, N, A, n, q1 in (("ks13", 2**13, 3692, 1344, 33), ("js2", 2**16, 30916, 1438, 28), ("jsB", 2**16, 34525, 1438, 28), ("jsC", 2**16, 51931, 1438, 28), ("pay16", 2**16, 62280, 1438, 28),
                         ("k69", 2**17, 69332, 1954, 28), ("k100", 2**17, 100656, 1954, 28), ("ksv17", 2**17, 114581, 1954, 28)):
    Z = (N - A) // 128 - 24; k = q1 + 5 + Z + 1
    print("%s: Z=%d k*=%d n-k*=%d free=%d" % (tag, Z, k, n - k, 3072 - (n - k)))
# 9. Poisson prediction of the malicious-verifier leak (review 2.5)
from math import exp
print("P[leak] = 1-exp(-16*242/3048) = %.3f" % (1 - exp(-16 * 242 / 3048)))
# 10. Pallas pad bias term
for nP in (29, 129, 139): print("eps_pre n_P=%d: 2^%.2f" % (nP, log2(nP) - 260.99))
# 11. 95%% exclusion from 0 failures in n samples
for n in (33, 40, 56, 209): print("0/%d excludes p > %.3f (95%%)" % (n, 1 - 0.05 ** (1 / n)))
