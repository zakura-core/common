#!/usr/bin/env python3
# exact-rational arithmetic for the tables of rc-theorem.md (own code)
from fractions import Fraction as Fr
from math import comb, log2
rho = Fr(1, 2**128 - 1)
def l2(x): return log2(x.numerator) - log2(x.denominator)
def two(e):  # 2^e for rational exponent given in hundredths, as an UPPER bound on a quoted "2^-a.bc"
    return Fr(2) ** 0  # unused
print("== eps_pre = n_P * 2^-260.99 (2^-260.99 taken as the rational 2^-260 * 2^-0.99 <= 2^-260 * 0.50348)")
u = Fr(50348, 100000) / 2**260            # >= 2^-260.99 (2^-0.99 = 0.503478...)
for name, nP in (("key-switch authorization (measured n_P)", 29), ("IronwoodJoinSplit<2> (measured)", 129),
                 ("key-switch validity (measured)", 139), ("any circuit with proof < 131,072 bytes: n_P < 4096", 4096)):
    print("  %-55s n_P=%5d  eps_pre <= 2^%.2f" % (name, nP, l2(nP * u)))
print("== residuals of the sufficient checks")
cU = {30916: 28263, 34525: 26583, 51931: 18423, 62280: 13563, 69332: 41731, 100656: 27031, 114581: 20491}
for d, c in cU.items():
    print("  stock-3072, matching check, %6d words: c_U rho = 2^%.3f" % (d, l2(c * rho)))
for N, D in ((13, 216676), (16, 1828066), (17, 3678448)):
    print("  q=0 full-rank certificate (Theorem SZ'), N=2^%d: (D+1) rho = 2^%.3f" % (N, l2((D + 1) * rho)))
ks = (13 + 3318 + 15 + 44 + 1343 + 13) * rho + Fr(1, 2**319)
print("  rule P_80, N=2^13, word-level check at the actual challenges: 4,746 rho + 2^-319 = 2^%.3f" % l2(ks))
print("  restart term of that check beyond Pr[not W51]: 12,045 rho = 2^%.3f" % l2(12045 * rho))
print("  random-direction exact test, one direction: 1/2^128 = 2^-128")
print("== non-general position sets (rank = n - k* fails although (CV) holds): exact probability")
def pr_L4(rows0, q0, rows1, q1):
    # A: 0 in Q1 and Q0 meets [0,8);  B: 1 in Q1 and Q0 meets [8,16); uniform distinct subsets, independent levels
    def meets(k):  # Pr[Q0 meets a fixed set of k rows]
        return 1 - Fr(comb(rows0 - k, q0), comb(rows0, q0))
    p0 = Fr(q1, rows1)                                   # Pr[0 in Q1] = Pr[1 in Q1]
    p01 = Fr(q1 * (q1 - 1), rows1 * (rows1 - 1))          # Pr[0,1 in Q1]
    a = meets(8)
    both = 1 - 2 * Fr(comb(rows0 - 8, q0), comb(rows0, q0)) + Fr(comb(rows0 - 16, q0), comb(rows0, q0))
    return 2 * p0 * a - p01 * both
for N, r0, q0, r1, q1 in ((13, 2**13, 58, 2**13, 33), (16, 2**18, 38, 2**17, 28), (17, 2**19, 38, 2**18, 28)):
    print("  N=2^%d: 2^%.3f" % (N, l2(pr_L4(r0, q0, r1, q1))))
print("== theorem bound  min(R, 1/p) * (eps_pre + eps_res), R = 16, generic eps_pre (n_P < 4096)")
e = 4096 * u
R = 16
print("  exact check, no information on p:                 R * eps_pre           = 2^%.2f" % l2(R * e))
for label, pf in (("p >= 1 - 2^-16.87 (stock-3072, seven circuits)", Fr(1, 2**16)), ("p >= 1 - 2^-11 (rank certificate, N=2^13, if (CV) never failed otherwise)", Fr(1, 2**11))):
    print("  exact check, %-60s eps_pre/p = 2^%.2f" % (label, l2(e / (1 - pf))))
for d, c in cU.items():
    print("  stock-3072 matching check %6d: (eps_pre + c_U rho)/(1 - 2^-16) = 2^%.3f ;  R * ( ) = 2^%.3f" % (
        d, l2((e + c * rho) / (1 - Fr(1, 2**16))), l2(R * (e + c * rho))))
print("  rule P_80 N=2^13 word-level check: R * (eps_pre + 2^-115.79) = 2^%.3f" % l2(R * (e + ks)))
for N, D in ((13, 216676), (16, 1828066), (17, 3678448)):
    print("  q=0 certificate N=2^%d: R * (eps_pre + (D+1) rho) = 2^%.3f" % (N, l2(R * (e + (D + 1) * rho))))
print("== release-at-cap variant: extra term (1-p)^R needs R >= 100/log2(1/(1-p))")
for lab, b in (("2^-17.12", 17.12), ("2^-16.87", 16.87), ("2^-11.13", 11.13)):
    import math
    print("  Pr[not Good] <= %s: R >= %d" % (lab, math.ceil(100 / b)))
print("== wasted work  Pr[not Good] * T_prove  (T_prove: rp-impl.md medians on x86, 0.22 s / 1.8 s / 3.2 s)")
for lab, b, t in (("stock-3072 N=2^16 exact or matching check", 17.12, 1.8), ("rank certificate N=2^13", 11.13, 0.22), ("rule P_80 seven circuits", 112.58, 3.2)):
    print("  %-45s <= 2^-%.2f * %.2f s = %.3g s per proof" % (lab, b, t, 2**-b * t))
