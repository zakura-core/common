# hyb-inherit: the level-0 bound recomputed in exact rationals from (i) the certified matching tails of cert.c,
# (ii) own degree counts. Every float read from the certificate is rounded UP before use.
from fractions import Fraction as Fr
from math import comb, log2
import re, sys
def read_cert(path):
    p = {0: Fr(1)}
    for line in open(path):
        m = re.match(r't=\s*(\d+)\s+p_t <= 2\^(-?[\d.]+)\s+\(([\d.e+-]+)\)', line)
        if m:
            t = int(m.group(1)); v = Fr(m.group(3)) * (1 + Fr(2, 10**6))   # printed with 7 significant digits: round up
            p[t] = min(Fr(1), v)
    return p
def l2(x): return log2(x) if x > 0 else float('-inf')
F1 = 2**128 - 1; rho = Fr(1, F1)
ROWS = 2**17 - 37
def Q(j): return Fr(1) if j == 0 else min(Fr(1), ROWS * comb(1192, j) * rho**j)
# E_D: per row 2074/2^128 given 13 non-colliding untwisted challenge values; collisions 13*2^17/2^128 + C(13,2)/2^128
PED = Fr(ROWS * 2074, 2**128) + Fr(13 * 2**17, 2**128) + Fr(78, 2**128)
bias = 1 + Fr(1, 2**37)
def total(p, D, cP, use_ED=True):
    th, thE = 16 - D, 13 - D
    P = lambda t: p[t] if t > 0 else Fr(1)
    main = sum(P(th - j) * Q(j) for j in range(0, th + 1))
    ed = (PED if use_ED else Fr(1)) * P(thE) + sum(P(thE - j) * Q(j) for j in range(1, max(thE, 0) + 1))
    return Fr(cP, F1) + bias * (main + ed), Fr(cP, F1), bias*P(th), bias*(PED if use_ED else Fr(1))*P(thE), bias*(main - P(th)) + bias*sum(P(thE - j) * Q(j) for j in range(1, max(thE,0) + 1))
print("Pr[E_D] <= 2^%.4f" % l2(PED)); print("Q_1 = 2^%.3f  Q_2 = 2^%.3f" % (l2(Q(1)), l2(Q(2))))
for (path, P_, cP, cPt) in [("cert_2048.log", 2048, 13768, 13 + 2820 + 6540 + 39 + 15 + 18 + 2), ("cert_2560.log", 2560, 13528, 13 + 2820 + 6300 + 39 + 15 + 18 + 2)]:
    p = read_cert(path)
    print("\n=== %d pad words; c_P = %d (as in t100-lvl0) or %d (with (A) counted in zeta = z^16, z^8, and (N) = 13) ===" % (P_, cP, cPt))
    print("certified matching tails log2 p_t:", " ".join("%d:%.3f" % (t, l2(p[t])) for t in range(1, 17)))
    for D in (1, 2, 3, 4, 5, 6, 7, 8):
        tot, a, b, c, d = total(p, D, cP)
        tot2 = total(p, D, cPt)[0]; tot3 = total(p, D, cP, use_ED=False)[0]
        print("criterion d_x >= %d (bad: d_x <= %d): total <= 2^%.3f  [challenge 2^%.3f | matching p_%d 2^%.3f | E_D*p_%d 2^%.3f | second-order 2^%.3f]   with c_P=%d: 2^%.3f   with Pr[E_D]:=1: 2^%.3f"
              % (D, D - 1, l2(tot), l2(a), 16 - D, l2(b), 13 - D, l2(c), l2(d), cPt, l2(tot2), l2(tot3)))
# exact rational: the dead-word family alone, C(1888,t) (985/2032)^(16 t)
print("\nexact rational, family 't dead words' (i=h=0, T empty): C(1888,t)*(985/2032)^(16t)")
for t in (1, 2, 8, 11, 13, 14, 15):
    v = comb(1888, t) * Fr(985, 2032)**(16*t); print("  t=%2d  log2 = %.6f" % (t, l2(v)))
# exact probability that one fixed mixed word is dead (16 lanes, 8 lanes with 984 and... per lane residue): lane L = 16 l' + l
def dead_exact(lp):
    v = Fr(1)
    for l in range(16):
        lane = 16*lp + l; res = 992 - (8 if lane < 96 else 7)
        v *= Fr(res, 2032)
    return v
print("exact Pr[a fixed word with l'=0 is dead] = 2^%.5f ; with l'=7: 2^%.5f ; bound used (985/2032)^16 = 2^%.5f" % (l2(dead_exact(0)), l2(dead_exact(7)), l2(Fr(985,2032)**16)))
exp_dead = sum(236 * dead_exact(lp) for lp in range(8)); print("expected number of dead words (exact) = %.6f = 2^%.4f" % (float(exp_dead), l2(exp_dead)))
