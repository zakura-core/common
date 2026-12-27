#!/usr/bin/env python3
"""All arithmetic of r3k-rederive in exact rationals (matching tails read from match_*.log as rigorous
upper bounds on log2 p_t and rounded up to a dyadic rational)."""
import math, re, sys
from fractions import Fraction as Fr
F = 2**128
rho = Fr(1, F - 1)
def lg(x): return math.log2(x.numerator) - math.log2(x.denominator) if x > 0 else float('-inf')
def up(l):  # rational >= 2^l
    e = math.floor(l * 1024) + 1
    # 2^(e/1024) upper bound as a fraction
    return Fr(math.ceil(2 ** ((e % 1024) / 1024) * 2**60) + 1, 2**60) * Fr(2) ** (e // 1024)
def tails(fn):
    p = {0: Fr(1)}
    for line in open(fn):
        m = re.search(r"t=\s*(\d+): log2 p_t <= (-?[\d.]+)", line)
        if m: p[int(m.group(1))] = min(Fr(1), up(float(m.group(2))))
    return p
def profile(name, B, first_block_idx, q0=38, q1=28, rows0=2**18, fold=(6,6,6,5,5,5,5), finalw=512, pads=3072):
    print("=" * 100); print(name)
    n_un = rows0 - q0
    NC = 2 + 2*sum(fold[:4]) + 16*q0 + 2 + 2*sum(fold[4:]) + 8*q1 + finalw
    print(f"  view rows: nc = {NC}, + 14 coefficient = {NC+14}; wire view_count = {NC+14-q1}; unopened level-0 rows n_un = {n_un}")
    nsl = 2 + sum(fold[:4]) + q0                 # slice vectors of D(T)
    nch_bs = 2 + sum(fold[:4]) + 2 + sum(fold[4:])  # challenge block slices
    dimD1 = nch_bs + q0 + q1
    pb = pads // 128
    kmix = dimD1 - pb
    print(f"  slice vectors: {nsl} = {2+sum(fold[:4])} challenge + {q0} positional; block slices: {dimD1} = {nch_bs} challenge + {q0+q1} positional; pad blocks {pb}; |K_mix| <= {kmix}")
    # degrees
    A0 = nsl + 1
    dA = (2*16 + fold[0]*8 + fold[1]*4 + fold[2]*2 + fold[3]*1) * (nsl - 1)
    dA_sub = (2 + fold[0] + fold[1]*4 + fold[2]*2 + fold[3]) * (nsl - 1)
    kmax = first_block_idx + kmix - 1            # largest block index of K'
    dB7 = kmax * (2*16 + 2*8 + 3*4)
    cN = 13
    cP = cN + dA + dB7 + 39 + 15 + 18 + 1 + 1
    cP_sub = cN + dA_sub + dB7 + 39 + 15 + 18 + 1 + 1
    print(f"  degrees: (N) {cN}; (A) {dA} (with zeta substitution {dA_sub}); (B7) {kmax} x 60 = {dB7}; (C) 39; (D2) 15; (D3) 18; G_5 1; g' 1")
    print(f"  c_P = {cP}: c_P/(2^128-1) = 2^{lg(cP*rho):.4f};   with the zeta substitution c_P = {cP_sub}: 2^{lg(cP_sub*rho):.4f}")
    dED = (fold[1]*4 + fold[2]*2) * (A0 - 1)
    nunt = 2 + fold[0] + fold[3]
    PrED = Fr(n_un * dED + nunt * rows0 + nunt*(nunt-1)//2, F)
    print(f"  E_D: A0 = [0,{A0}); degree {dED} per row; {nunt} untwisted challenge values; Pr[E_D] <= 2^{lg(PrED):.4f}")
    k = NC + 13 + 16
    Q = lambda j: Fr(1) if j == 0 else min(Fr(1), n_un * math.comb(k + 13, j) * rho**j)
    print(f"  k <= {k}; Q_1 = 2^{lg(Q(1)):.3f}, Q_2 = 2^{lg(Q(2)):.3f}")
    p = tails(f"match_3072_B{B}.log")
    bias = 1 + Fr(1, 2**37)
    print(f"  matching tails (log2, upper bounds): " + " ".join(f"p_{t}:{lg(p[t]):.2f}" for t in (1,2,3,5,8,10,11,13,14)))
    print("  criterion   total(log2)  [challenge]  [no-E_D variant: sum_j p_(thE-j) Q_j]  | refined: total, matching part, Pr[E_D]p_thE | with zeta: total")
    for Dc in range(1, 13):
        th, thE = 16 - Dc, 13 - Dc
        simple = sum(p[thE - j] * Q(j) for j in range(0, thE + 1))
        refined = sum(p[th - j] * Q(j) for j in range(0, th + 1)) + PrED * p[thE] + sum(p[thE - j] * Q(j) for j in range(1, thE + 1))
        tot_s = cP * rho + bias * simple
        tot_r = cP * rho + bias * refined
        tot_z = cP_sub * rho + bias * min(simple, refined)
        print(f"  d_x >= {Dc:2d}:  {lg(min(tot_s,tot_r)):9.3f}   {lg(cP*rho):9.3f}   simple {lg(tot_s):9.3f} (matching part {lg(simple):8.2f})  | refined {lg(tot_r):9.3f} ({lg(refined):8.2f}; {lg(PrED*p[thE]):8.2f}) | {lg(tot_z):9.3f}")
    return cP
profile("pinned Recovery: IronwoodJoinSplit<2>, Policy::new(15,[6,8],18,3,30916,Some([14,10])) -> packed_log 16; PAD_WORDS = 3072; first_block 34560 (block 270), 242 mixed blocks", 242, 270)
if len(sys.argv) > 1:
    profile("same N = 2^16 geometry, data_words 34525 (first block 242, 270 mixed blocks) [data size from hyb-scope's log]", 270, 242)
    profile("same N = 2^16 geometry, data_words 51931 (first block 106, 406 mixed blocks) [data size from hyb-scope's log]", 406, 106)
    profile("same N = 2^16 geometry, data_words 62280 (first block 25, 487 mixed blocks) [data size from hyb-scope's log]", 487, 25)
# bias factor
draws = 242 * 128
print("=" * 100)
print(f"modulo bias: {draws} draws, remaining <= 3048: product of (1 + rem/2^64) <= exp({draws}*3048/2^64) = 1 + 2^{math.log2(draws*3048/2**64):.2f}")
