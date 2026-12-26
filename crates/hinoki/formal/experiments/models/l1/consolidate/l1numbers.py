# l1numbers.py -- arithmetic of the level-1 bound of level1.md, written for the consolidation
# (independent of rank/prob.py and review/prob_r.py; exact rationals for every position law).
# Inputs taken from elsewhere: the matching tail p'_r of l1-match.md section 5
# (match/mb_new.log, review/mbr_new.log; re-run here as mb_new_rerun.log).
from fractions import Fraction as Fr
from math import comb, log2
import sys
N0, Q0, N1, Q1 = 2**17, 37, 2**16, 28
M = 2**14                      # octets
def l2(x): return log2(float(x)) if x > 0 else float('-inf')
def hyp_ge(N, K, n, j):        # Pr[Hyp(N, K marked, n drawn) >= j]
    return sum(Fr(comb(K, i) * comb(N - K, n - i), comb(N, n)) for i in range(j, min(K, n) + 1))
def hyp_eq(N, K, n, j): return Fr(comb(K, j) * comb(N - K, n - j), comb(N, n))

# matching tail, new reserve (662 pads), r = 1..7, times the modulo-bias factor
p = [None, 2.7596e-5, 3.8057e-10, 3.4970e-15, 2.4087e-20, 1.3266e-25, 6.0854e-31, 2.3914e-36]
if len(sys.argv) > 1:          # optional: values of a re-run, one per line
    vals = [float(x) for x in open(sys.argv[1]).read().split()]
    for r in range(1, 8): assert abs(vals[r-1] / p[r] - 1) < 2e-4, (r, vals[r-1], p[r]); p[r] = max(p[r], vals[r-1])
p = [None] + [Fr(x) * (1 + Fr(1, 2**38)) * Fr(100001, 100000) for x in p[1:]]   # rounded up by 1e-5
print("p'_r (log2), r=1..7:", " ".join("%.3f" % l2(x) for x in p[1:]))

# n_max >= j: a shell S in {0},{1},{2,3},{4..7},{8..15}, exactly |S|-1 of its rows opened (the remaining row
# is the unopened x), and >= j of the 37 level-0 positions among the 8|S| positions of the octets of S.
shells = [1, 1, 2, 4, 8]
def nmax_ge(j):
    return sum(hyp_eq(N1, s, Q1, s - 1) * hyp_ge(N0, 8 * s, Q0, j) for s in shells)
nm = [None] + [nmax_ge(j) for j in range(1, 8)]
print("Pr[n_max >= j] (log2), j=1..7:", " ".join("%.2f" % l2(x) for x in nm[1:]))
E_L1 = hyp_ge(N1, 16, Q1, 11); L_0 = hyp_ge(N0, 128, Q0, 13)
print("Pr[E_L1] = 2^%.1f   Pr[L_0] = 2^%.1f" % (l2(E_L1), l2(L_0)))

# occupancy profiles: c[i] = number of octets holding exactly i of the 37 positions, i = 1..8
def profiles(rem, maxpart):
    if rem == 0: yield (); return
    for part in range(min(rem, maxpart), 0, -1):
        for rest in profiles(rem - part, part): yield (part,) + rest
tot = Fr(0); cnt = 0
PN = {m: Fr(0) for m in range(2, 9)}; PNp = dict(PN); PNlow = dict(PN)
den = comb(8 * M, Q0)
for prof in profiles(Q0, 8):
    cnt += 1; m = len(prof)
    ways = 1; left = M
    from collections import Counter
    for size, c in Counter(prof).items():
        ways *= comb(left, c) * comb(8, size) ** c; left -= c
    pr = Fr(ways, den); tot += pr
    # given the profile the occupied set is a uniform m-subset of the M octets
    low2 = 1 - Fr(comb(M - 32, m) + 32 * comb(M - 32, m - 1), comb(M, m))
    for mm in range(2, 9):
        if sum(prof[:mm]) >= 8:
            PN[mm] += pr; PNlow[mm] += pr * low2
        if sum(prof[1:mm + 1]) >= 8: PNp[mm] += pr
assert tot == 1
print("profiles", cnt, "total probability exactly 1")
for mm in range(2, 8):
    print("  m=%d  Pr[N_m>=8]=2^%.2f  Pr[N'_m>=8]=2^%.2f  Pr[N_m>=8,E_2low]=2^%.2f" % (mm, l2(PN[mm]), l2(PNp[mm]), l2(PNlow[mm])))
q = Fr(41, N1 - 27)
terms = [comb(28, rho) * q ** rho * (PNp[rho + 2] + PNlow[rho + 2]) for rho in range(0, 6)]
tail = comb(28, 6) * q ** 6
E_GP = L_0 + sum(terms) + tail
print("Pr[E_GP'] <= 2^%.2f ; rho terms:" % l2(E_GP), " ".join("%.2f" % l2(t) for t in terms), "; tail %.2f" % l2(tail))

# composition:  gen-B at some unopened level-1 row, outside the challenge events, needs
#   t' >= max(1, 7 - n_max)  outside E_GP' u E_L1,   t' >= 1 on E_GP' u E_L1.
alias = p[7] + sum(nm[j] * p[7 - j] for j in range(1, 7))
exc = p[1] * (E_GP + E_L1)
F = Fr(2) ** 128
chal = {"(K_x), all 2^16 rows": Fr(2**16 * (2689786 + 160), 2**128 - 1),
        "(B_x), all 2^16 rows": Fr(2**16 * 255765, 2**128),
        "(A)": Fr(7140, 2**128),
        "E_e1": Fr(comb(37, 7) * 3, 2**128),
        "E'_D": Fr(19216, 2**128 - 1),
        "not N": Fr(14, 2**128 - 1),
        "a batching scalar is 0 (2^-121, l1-match)": Fr(128, 2**128),
        "Theorem R": Fr(2) ** Fr(-99) * Fr(76, 100)}        # 2^-99.4 = 0.758 * 2^-99, rounded up
for k, v in chal.items(): print("  %-40s 2^%.1f" % (k, l2(v)))
ch = sum(chal.values())
total = alias + exc + ch
print("alias/shell rows against the matching tail: 2^%.2f" % l2(alias))
print("   terms: p'_7 = 2^%.2f ;" % l2(p[7]), " ".join("j=%d: 2^%.2f" % (j, l2(nm[j] * p[7 - j])) for j in range(1, 7)))
print("p'_1 (Pr[E_GP'] + Pr[E_L1]): 2^%.2f" % l2(exc))
print("challenge and scale events: 2^%.2f" % l2(ch))
print("TOTAL  Pr[some unopened level-1 row is class B] <= %.4g = 2^%.2f" % (float(total), l2(total)))
# what a proof of r = 0 outside an explicit low-region event would give (NOT proved): only the rho = 0 term
exc0 = p[1] * (L_0 + terms[0] + E_L1)
print("if r = 0 were proved (not proved): 2^%.2f" % l2(alias + exc0 + ch))
# with level 0 (k0.md Corollary 7.1: 2^-98.6)
print("both trees, class-B clause: <= 2^%.2f" % l2(total + Fr(2) ** Fr(-98) * Fr(66, 100)))
