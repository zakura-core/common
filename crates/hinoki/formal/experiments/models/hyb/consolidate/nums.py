#!/usr/bin/env python3
"""Exact-rational recomputation of every number quoted in notes/hybrid.md (consolidation).
Inputs that are NOT recomputed here: the certified matching tails p_t (hyb-inherit cert_2048.log,
log2 upper bounds, converted to rational upper bounds below), c_P = 13,768, the E_D count."""
from fractions import Fraction as Fr
from math import comb, log2
def lg(x):
    x = Fr(x); return log2(x.numerator) - log2(x.denominator) if x.numerator.bit_length() < 1000 and x.denominator.bit_length() < 1000 else (x.numerator.bit_length() - x.denominator.bit_length()) + log2(Fr(x.numerator, 1 << (x.numerator.bit_length()-64)) if x.numerator.bit_length() > 64 else x.numerator) - log2(Fr(x.denominator, 1 << (x.denominator.bit_length()-64)) if x.denominator.bit_length()>64 else x.denominator) - 0 if False else _lg(x)
def _lg(x):
    n, d = x.numerator, x.denominator
    sn, sd = max(0, n.bit_length() - 80), max(0, d.bit_length() - 80)
    return log2(n >> sn) + sn - log2(d >> sd) - sd
lg = _lg
H = Fr(1, 2**256); F = 2**128; rho = Fr(1, F - 1)
def up(e):  # rational upper bound for 2^-e, e given to 4 decimals (already rounded up in the cert log)
    k = int(e); f = e - k            # 2^-e = 2^-k * 2^-f ; 2^-f <= ceil(2^-f * 1e12)/1e12
    import math
    return Fr(math.ceil(2**(-f) * 10**12) + 1, 10**12) / 2**k
print("== tier 1, stand-in (N=2^15, 30,100 words, 2,048 pads) ==")
pt = {0: Fr(1), 1: up(5.8255), 2: up(12.6548), 3: up(20.0693), 4: up(27.8987), 5: up(36.0497), 6: up(44.4629),
      7: up(53.0972), 8: up(61.9220), 9: up(70.9136), 10: up(80.0526), 11: up(89.3227), 12: up(98.7093),
      13: up(108.1989), 14: up(117.7784), 15: up(127.4347), 16: up(137.1542)}
cP = 14 + 7140 + 6540 + 39 + 15 + 18 + 1 + 1
assert cP == 13768
ED = Fr(131035 * 2074 + 13 * 2**17 + 78, 2**128)
Q = lambda j: 131035 * comb(1192, j) * rho**j
def l0(D):
    th, thE = 16 - D, 13 - D
    s = sum(pt[th - j] * (Q(j) if j else 1) for j in range(0, th + 1))
    s += ED * pt[thE] + sum(pt[thE - j] * Q(j) for j in range(1, thE + 1))
    return cP * rho + (1 + Fr(1, 2**37)) * s
print(" c_P rho           log2 = %.4f" % lg(cP * rho))
print(" Pr[E_D]           log2 = %.4f" % lg(ED))
print(" Q_1               log2 = %.4f" % lg(Q(1)))
for D in (2, 3, 4): print(" Pr[some unopened level-0 row has d_x <= %d]  log2 <= %.4f" % (D - 1, lg(l0(D))))
print(" p_14 certified <= 0.5832*2^-117 :", pt[14] <= Fr(5832, 10000) / 2**117, "; > 0.5824*2^-117 :", Fr(35076, 10**40) > Fr(5824, 10000) / 2**117)
print(" total + eps_coll(2^-217) log2 = %.4f" % lg(l0(2) + Fr(1, 2**217)))

def KP():
    return Fr(1, F**16) + sum((k * rho)**(16 // k) * Fr(1, F**(k - 1)) for k in range(1, 17))
E_rho = KP()
print("== Lemma KP ==  E|F|^-rho_xy log2 <= %.3f ; Pr[rho<=1] log2 <= %.2f" % (lg(E_rho), lg((2 * rho)**8)))

def profile(name, n0, q0, n1, q1, depth0, nfin=2**20, nseed=6, ng=64):
    h0, h1 = n0 - q0, n1 - q1
    print("== %s : level 0 %d rows / %d opened (hidden %d), level 1 %d rows / %d opened (hidden %d) ==" % (name, n0, q0, h0, n1, q1, h1))
    print(" bytes saved %d ; salts kept %d bytes" % (q0 * 32, q1 * 32))
    print(" eps_salt1: per query log2 %.4f ; constant C(h1,2)/2^256 log2 %.3f ; q1*h1/2^256 log2 %.2f" % (lg(h1 * H), lg(comb(h1, 2) * H), lg(q1 * h1 * H)))
    print(" eps_leaf0 position-bound: per query 2^-256")
    d0 = comb(n0, 2) * E_rho
    print(" eps_leaf0 position-free : per query log2 %.4f ; delta_0 <= C(n0,2) E|F|^-rho log2 %.2f" % (lg(h0 * H), lg(d0)))
    na = n0 + n1
    print(" salted today: per query log2 %.4f ; constant log2 %.3f" % (lg(na * H), lg(comb(na, 2) * H)))
    for e in (64, 100, 128):
        Qq = 2**e; QX = Qq + 1
        fs_h = Qq * H * (1 + Fr(1, 2**760)) + (depth0 * Qq + (1 + ng) * Qq + nfin * QX) * H
        fs_s = Qq * H + (depth0 * Qq + (1 + ng) * Qq + nfin * QX) * H
        prg = nseed * Qq * H
        salt1 = ((Qq + q1) * h1 + comb(h1, 2)) * H
        leaf_pb = (Qq + q0) * H
        leaf_pf = (Qq + q0) * h0 * H + d0
        conv = (n0 * Qq + (n0 - 1) * Qq + Qq + 2) * H
        dh_pb = prg + fs_h + salt1 + leaf_pb
        dh_pf = prg + fs_h + salt1 + leaf_pf
        rel_pb = dh_pb + (nseed + 1) * Qq * H + fs_s + conv
        rel_pf = dh_pf + (nseed + 1) * Qq * H + fs_s + conv
        leaf_h_pb = salt1 + leaf_pb; leaf_h_pf = salt1 + leaf_pf
        salted = (Qq + q0 + q1) * na * H + comb(na, 2) * H
        print(" Q=2^%d: hash part of Delta_h pb %.2f pf %.2f | Delta_rel pb %.2f pf %.2f | leaf terms hybrid pb %.2f pf %.2f | leaf terms salted %.2f | FS term n_fin(Q+1)/2^256 %.2f"
              % (e, lg(dh_pb), lg(dh_pf), lg(rel_pb), lg(rel_pf), lg(leaf_h_pb), lg(leaf_h_pf), lg(salted), lg(nfin * QX * H)))
profile("stand-in N=2^15", 2**17, 37, 2**16, 28, 17)
profile("real Recovery-ladder N=2^16 (formulas carried over; tier 1 NOT proved)", 2**18, 38, 2**17, 28, 18)
profile("N=2^17 (same remark)", 2**19, 38, 2**18, 28, 19)
print("== scope constants (hyb-scope) ==")
for cp in (29250, 28770): print(" c_P = %d : c_P rho log2 = %.3f" % (cp, lg(cp * rho)))
print(" 62*121 =", 62 * 121, "; 353*60 =", 353 * 60, "; 361*60 =", 361 * 60)
print(" 7502+21180+39+15+18+14+2 =", 7502 + 21180 + 39 + 15 + 18 + 14 + 2, "; 7502+21660+... =", 7502 + 21660 + 88)
print(" counting obstruction 51,931 words: 64 + 736 + 314 =", 64 + 736 + 314, "> 1024")
