# rp-hybrid: INTEGER-ONLY certificate of the matching tail p_1 under rule P_80 (no floating point in the bound).
#   p_1 = sum_{i,j,h} C(NPW,i) C(8B,j) C(B-ceil(j/8),h) C(SP-16i, tau-16i) (tau/CAND)^E   (terms with tau < CAND; tau >= CAND never occurs: asserted)
#   tau = i+j+h-1, 16 i <= tau <= SP, tau >= 1, 2 tau - 16 i <= E = 16 j + 128 h, j <= 8 kappa, h <= B - ceil(j/8).
# Each term is bounded by 2^(k/64), k an integer computed with exact integer arithmetic:
#   log2 C(n,m) <= bit_length(C(n,m))                       (exact big integers)
#   log2(CAND/tau) >= a_tau/4096, a_tau the largest integer with 2^a_tau * tau^4096 <= CAND^4096   (verified with exact big integers)
#   k := 64 * (sum of the four bit lengths) - floor(E * a_tau / 64)        (int64; magnitudes < 2^40)
# p_1 <= sum_k count_k * 2^(k/64) + (number of terms with k < -64*2000) * 2^-2000, and 2^(r/64) <= c_r/2^60 with c_r^64 >= 2^(r + 3840) (verified).
import sys, math
import numpy as np
from fractions import Fraction as Fr
def run(B, kappa, rw=80, P=3072):
    SP = P - 16*rw; CAND = SP - SP//128; NPW = P//16 - rw
    # a_tau
    big = CAND**4096; a = np.zeros(SP+1, dtype=np.int64)
    for tau in range(1, CAND):
        g = int(math.floor(4096*math.log2(CAND/tau)))
        while (1 << g) * tau**4096 > big: g -= 1
        while (1 << (g+1)) * tau**4096 <= big: g += 1
        assert (1 << g) * tau**4096 <= big
        a[tau] = g
    def blrow(n, mmax):  # bit lengths of C(n, m), m = 0..mmax (0 for m > n: such terms are excluded below)
        out = np.zeros(mmax+1, dtype=np.int64); c = 1
        for m in range(0, mmax+1):
            if m > n: break
            out[m] = c.bit_length(); c = c*(n-m)//(m+1)
        return out
    bl_i = blrow(NPW, NPW)
    bl_j = blrow(8*B, 8*kappa)
    bl_h = np.stack([blrow(B - c, B) for c in range(kappa+1)])          # [ceil(j/8)][h]
    J = np.arange(0, 8*kappa+1, dtype=np.int64)[:, None]; Hh = np.arange(0, B+1, dtype=np.int64)[None, :]
    cj = (J + 7)//8
    base = bl_j[J] + bl_h[cj, Hh]
    okh = Hh <= B - cj
    E = 16*J + 128*Hh
    LOW = -64*2000; hist = np.zeros(-LOW + 64*400 + 1, dtype=np.int64); nlow = 0; nterms = 0; kmax = -10**18
    for i in range(0, NPW+1):
        tau = i + J + Hh - 1
        ok = okh & (tau >= max(16*i, 1)) & (tau <= SP) & (2*tau - 16*i <= E) & ((i + J + Hh) > 0)
        if not ok.any(): continue
        assert int(tau[ok].max()) < CAND
        blT = blrow(SP - 16*i, SP)
        tt = np.clip(tau, 0, SP); mm = np.clip(tau - 16*i, 0, SP)
        k = 64*(int(bl_i[i]) + base + blT[mm]) - (E * a[tt])//64
        k = k[ok]; nterms += k.size; kmax = max(kmax, int(k.max()))
        nlow += int((k < LOW).sum()); k = k[k >= LOW]
        assert int(k.max(initial=LOW)) - LOW < hist.size
        hist += np.bincount(k - LOW, minlength=hist.size)
    # exact evaluation
    c = []
    for r in range(64):
        g = int(math.ceil(2**(r/64) * 2**60)) + 4096
        while (g-1)**64 >= 2**(r + 3840): g -= 1
        assert g**64 >= 2**(r + 3840); c.append(Fr(g, 2**60))
    tot = Fr(nlow, 2**2000)
    for idx in np.nonzero(hist)[0]:
        k = int(idx) + LOW; tot += int(hist[idx]) * c[k % 64] * Fr(2)**(k//64)
    n, d = tot.numerator, tot.denominator
    e = n.bit_length() - d.bit_length() + 1     # tot < 2^e
    assert tot < Fr(2)**e
    print(f"B={B} kappa={kappa} rw={rw}: terms={nterms} max k/64={kmax/64:.3f} low-bucket terms={nlow} ; CERTIFIED (integers only): p_1 < 2^{e}", flush=True)
if __name__ == "__main__":
    for B, kappa in ((242, 84), (270, 84), (406, 84), (487, 84), (488, 84), (542, 86), (787, 86), (896, 86), (1000, 86)):
        run(B, kappa)
