# rp-hybrid: tier-2 bound Delta_rel (formulas of r3k-tier2.md section 6), stock 3,072 pads against rule P_80. Own code, exact rationals.
# The only terms that use the mixer: (a) the level-0 leaf at the end of the Fiat-Shamir path: Q_B * E max_sigma Pr[row_0 = sigma]
#   stock: Lemma K, 2^-256 (1 + 2^-760);  rule P_80: rank(R_x G) = 16 for every pi and all scales, so |F|^-16 = 2^-2048
# (b) delta_0 of the position-free leaf: stock C(n0,2) 2^-886.63 (Lemma KP); rule: C(n0,2) 2^-2048.
from fractions import Fraction as Fr
from math import comb, log2
def lb(x):
    n, d = x.numerator, x.denominator
    f = lambda v: (v.bit_length() - 64) + log2(v >> (v.bit_length() - 64)) if v.bit_length() > 64 else log2(v)
    return f(n) - f(d)
T = Fr(1, 2**256); RHO = Fr(1, 2**128 - 1)
kp_stock = Fr(1, 2**(128*16)) + sum((k*RHO)**(16//k) * Fr(1, 2**(128*(k-1))) for k in range(1, 17))
print("Lemma KP stock E|F|^-rho_xy <= 2^%.3f ; rule P_80: |F|^-16 = 2^-2048" % lb(kp_stock))
geo = {16: (2**18, 38, 18, 2**17, 28), 17: (2**19, 38, 19, 2**18, 28), 13: (2**13, 58, 13, 2**13, 33)}
def delta_rel(N, Q, nfin, ng, rule, pf, nseed=6):
    n0, q0, d0, n1, q1 = geo[N]; J0 = n0 - q0; J1 = n1 - q1
    QT = QX = QA = QB = QN = Q
    leafK = Fr(1, 2**2048) if rule else T*(1 + Fr(1, 2**760))
    eps_prg = nseed*QX*T
    eps_fsh = QB*leafK + (d0*QN + (1 + ng)*QT + nfin*(QX + 1))*T
    eps_salt1 = ((QA + q1)*J1 + comb(J1, 2))*T
    d0_ = comb(n0, 2)*(Fr(1, 2**2048) if rule else kp_stock)
    eps_leaf0 = (QB + q0)*J0*T + d0_ if pf else (QB + q0)*T
    eps_prgs = (nseed + 1)*QX*T
    eps_fss = QA*T + (d0*QN + (1 + ng)*QT + nfin*(QX + 1))*T
    eps_conv = (n0*QA + (n0 - 1)*QN + QT + 2)*T
    return eps_prg + eps_fsh + eps_salt1 + eps_leaf0 + eps_prgs + eps_fss + eps_conv, eps_prg + eps_fsh + eps_salt1 + eps_leaf0
for N in (16, 17, 13):
    for pf in (False, True):
        for env, (nfin, ng) in (("measured", (2**11, 2**9)), ("fallback", (2**20, 2**12))):
            row = []
            for Q in (2**64, 2**100, 2**128):
                a, _ = delta_rel(N, Q, nfin, ng, False, pf); b, hb = delta_rel(N, Q, nfin, ng, True, pf)
                row.append("%.4f/%.4f (diff %.2e)" % (lb(a), lb(b), lb(a) - lb(b)))
            print(f"N=2^{N} leaf={'position-free' if pf else 'position-bound'} {env}: Delta_rel stock/rule at Q=2^64,2^100,2^128: " + " ; ".join(row))
