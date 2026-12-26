# prob.py -- exact arithmetic for the level-1 bound (notes: l1-rank.md, sections 6-7).
# Position model: Q0 uniform 37-subset of [2^17], Q1 uniform 28-subset of [2^16], independent.
from fractions import Fraction as Fr
from math import comb, log2
import sys
N0, N1, q0, q1 = 1<<17, 1<<16, 37, 28
def l2(x): return log2(float(x)) if x>0 else float('-inf')
def hyp_ge(N, M, n, j):  # Pr[ |S n A| >= j ], S uniform n-subset of [N], |A| = M
    tot = comb(N, n)
    return Fr(sum(comb(M, i)*comb(N-M, n-i) for i in range(j, min(M, n)+1)), tot)

# matching tail tau_t = Pr[deficiency >= t for some admissible K1] (row-condition.md section 6,
# formal/experiments/models/consolidate/matchbound_t.log, NK=92), rounded up, times the modulo-bias factor
tau = {1:1.7635e-2, 2:1.5508e-4, 3:9.0898e-7, 4:3.9963e-9, 5:1.4060e-11, 6:4.1241e-14, 7:1.0380e-16}
tau = {t: v*(1+2.0**-38) for t, v in tau.items()}
print("tau_t (log2):", {t: round(l2(v), 2) for t, v in tau.items()})

# ---- 1. occupancy profiles of Q0 over the 2^14 octets (8 positions each): exact law of N_m = sum of the m largest occupancies
def partitions(n, maxpart):
    if n == 0: yield []; return
    for p in range(min(n, maxpart), 0, -1):
        for rest in partitions(n-p, p): yield [p]+rest
tot0 = comb(N0, q0)
octs = N0//8
PN = {m: Fr(0) for m in range(1, 9)}   # Pr[N_m >= 8]
PNs = {m: Fr(0) for m in range(1, 9)}  # Pr[N'_m >= 8], N'_m = n_(2)+...+n_(m+1) (m largest occupancies after removing one largest)
PN2 = {m: Fr(0) for m in range(1, 9)}  # Pr[N_m >= 8 and at least two occupied octets below 32]
def two_low(o):  # Pr[>= 2 of the o occupied octets lie in a fixed set of 32 octets] (occupied set uniform given the profile)
    return 1-Fr(comb(octs-32, o)+32*comb(octs-32, o-1), comb(octs, o))
Ps = {}                                # law of s = 37 - #occupied octets
check = Fr(0); nprof = 0
for parts in partitions(q0, 8):
    nprof += 1
    cnt = {}
    for p in parts: cnt[p] = cnt.get(p, 0)+1
    ways = 1; left = octs
    for p, c in cnt.items():
        ways *= comb(left, c)*comb(8, p)**c; left -= c
    pr = Fr(ways, tot0); check += pr
    s = q0-len(parts); Ps[s] = Ps.get(s, Fr(0))+pr
    for m in range(1, 9):
        if sum(parts[:m]) >= 8: PN[m] += pr; PN2[m] += pr*two_low(len(parts))
        if sum(parts[1:m+1]) >= 8: PNs[m] += pr
assert check == 1
print("occupancy profiles:", nprof, " total probability 1 (exact)")
print("Pr[s >= j] (s = 37 - #occupied octets):", {j: round(l2(sum(v for k, v in Ps.items() if k >= j)), 2) for j in range(1, 8)})
print("Pr[N_m >= 8], m=1..8 (log2):", {m: round(l2(PN[m]), 2) for m in range(1, 9)})

# ---- 2. sequential dependency count for the level-1 points (Lemma 6.2): per step at most 41 bad rows
qb = Fr(41, N1-27)
def PR(rho): return min(Fr(1), comb(q1, rho)*qb**rho)
print("Pr[r_1 >= rho | Q0] <= C(28,rho) (41/(2^16-27))^rho :", {r: round(l2(PR(r)), 2) for r in range(0, 8)})
PL0 = hyp_ge(N0, 128, q0, 13)       # r_0 >= 1 needs >= 13 opened positions in [128,256)
PL1 = hyp_ge(N1, 16, q1, 11)        # exceptional low event for the explicit n: >= 11 opened rows in [16,32)
Poct = min(Fr(1), octs*hyp_ge(N0, 8, q0, 7))  # some octet with >= 7 opened positions (union bound)
print("Pr[L_0] = %.2f  Pr[E_L1] = %.2f  Pr[some octet with >= 7 opened] <= %.2f  (log2)" % (l2(PL0), l2(PL1), l2(Poct)))
print("Pr[N'_m >= 8], m=1..8 (log2):", {m: round(l2(PNs[m]), 2) for m in range(1, 9)})
print("Pr[N_m >= 8 and E_2low], m=1..8 (log2):", {m: round(l2(PN2[m]), 2) for m in range(1, 9)})
terms0 = [PN[rho+2]*PR(rho) for rho in range(0, 6)]
EGP0 = sum(terms0)+PR(6)+PL0
print("first form (Theorem B without C2): terms rho=0..5 (log2):", [round(l2(t), 2) for t in terms0], " rho>=6:", round(l2(PR(6)), 2), " Pr[E_GP] <= 2^%.2f" % l2(EGP0))
termsA = [PNs[rho+2]*PR(rho) for rho in range(0, 6)]
termsB = [PN2[rho+2]*PR(rho) for rho in range(0, 6)]
EGP = sum(termsA)+sum(termsB)+PR(6)+PL0
print("refined form: terms N' rho=0..5 (log2):", [round(l2(t), 2) for t in termsA])
print("              terms N and E_2low rho=0..5 (log2):", [round(l2(t), 2) for t in termsB], " rho>=6:", round(l2(PR(6)), 2))
print("Pr[E_GP'] <= 2^%.2f" % l2(EGP))

# ---- 3. the explicit count n(x): shells -1,0,1,2,3 (rows 0 | 1 | 2,3 | 4..7 | 8..15), octet region = positions of the shell
shells = [(1, 8), (1, 8), (2, 16), (4, 32), (8, 64)]     # (number of rows, number of level-0 positions)
def sat(rows):  # Pr[exactly rows-1 of the shell's rows are opened]  (one unopened row x, the rest in Q1)
    return Fr(comb(rows, rows-1)*comb(N1-rows, q1-(rows-1)), comb(N1, q1))
Pn = {}
for j in range(1, 8):
    Pn[j] = sum(sat(r)*hyp_ge(N0, pos, q0, j) for r, pos in shells)
print("Pr[n_max >= j] <= (union over the five shells), j=1..7 (log2):", {j: round(l2(Pn[j]), 2) for j in Pn})
print("   by shell, j=1:", [round(l2(sat(r)*hyp_ge(N0, pos, q0, 1)), 2) for r, pos in shells])

# ---- 4. total
main = tau[7] + sum(tau[7-j]*float(Pn[j]) for j in range(1, 7)) + float(Pn[7])   # n_max >= 7: no information, counted in full
exc = tau[1]*float(EGP+PL1+Poct)
# challenge / scale events (all under H-ind / D_int; see notes section 7)
ch = {"(K_x) all rows, k0.md Cor 5.1": 2.0**-90.6,
      "(A): Delta_A = 0": 7140/2.0**128,
      "(B_x) all 2^16 rows": 2.0**16*255765/2.0**128,
      "E_e1: C(37,7) * 3 / 2^128": comb(37, 7)*3/2.0**128,
      "Theorem R (scales)": 2.0**-99.4,
      "E_D + (N) + zero batching scalar (inherited)": 2.0**-99.9+2.0**-120}
chs = sum(ch.values())
print("matching/positional main part: 2^%.2f   [tau_7 = 2^%.2f ; terms j=1..6: %s]" % (l2(main), l2(tau[7]), [round(l2(tau[7-j]*float(Pn[j])), 2) for j in range(1, 7)]))
print("exceptional part tau_1 * (Pr[E_GP] + Pr[E_L1] + Pr[octet>=7]): 2^%.2f" % l2(exc))
print("challenge and scale events: 2^%.2f" % l2(chs), {k: round(l2(v), 1) for k, v in ch.items()})
print("TOTAL  Pr[some unopened level-1 row is class B] <= 2^%.2f  (= %.3e)" % (l2(main+exc+chs), main+exc+chs))
print("for comparison, without the E_GP term (i.e. if R = 0 were proved): 2^%.2f" % l2(main+chs+tau[1]*float(PL1+Poct)))
print("for comparison, with the first form of E_GP (no Theorem C2): 2^%.2f" % l2(main+chs+tau[1]*float(EGP0+PL1+Poct)))
