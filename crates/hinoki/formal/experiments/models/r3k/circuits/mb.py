# mb.py -- own implementation (r3k-circuits) of the matching union bound and of the Theorem L0+ formula
# for an arbitrary compact profile (16 level-0 lanes, 8 level-1 lanes, final lanes 128).
# Written from the statement re-derived in notes/r3k-circuits.md section 3; it does NOT import mbp.py or
# l0plus.py (those are only called by xcheck.py for comparison).
#
# Matching graph M(pi, K_mix):
#   left : NP pad words outside the reserve (16 private pads each, all spendable),
#          the 8 words of each block of K_mix (16 mixed positions, 16 different final lanes),
#          one vertex per mixed block outside K_mix (128 mixed positions, one per final lane);
#   right: the SP = P - R spendable pads; a mixed position is joined to pi(position) if that pad is spendable.
# t(pi) = max deficiency over all K_mix with at most NK blocks.  Union bound over minimal Hall violators
# (i pad words, j word vertices, h block vertices, T = N(S), |T| = i + j + h - t):
#   term = C(NP,i) C(8 NMB, j) C(NMB - ceil(j/8), h) C(SP - 16 i, |T| - 16 i) * min(1, A, B)
#   A = ((RES + |T|)/ALLOWED)^E,  E = 16 j + 128 h
#   B = sum_{e >= e0} C(E,e) (|T|/D)^e (RES/D)^(E-e),  e0 = max(0, 2|T| - 16 i),  D = ALLOWED - min(j + h, NMB) + 1
#   constraints: |T| >= 16 i, |T| <= SP, j <= 8 NK, ceil(j/8) + h <= NMB, and the term is 0 if e0 > E.
# Floating point: natural logs in float64; every total is multiplied by (1 + 1e-6) at the end.  This is a
# numerical evaluation with a generous margin, not an interval certificate (the task `cert` owns that).
import math, sys
import numpy as np

_LF = np.concatenate(([0.0], np.cumsum(np.log(np.arange(1, 200001, dtype=np.float64)))))
def lC(n, k):
    n = np.asarray(n, dtype=np.int64); k = np.asarray(k, dtype=np.int64)
    bad = (k < 0) | (k > n) | (n < 0)
    kk = np.where(bad, 0, k); nn = np.where(bad, 0, n)
    return np.where(bad, -np.inf, _LF[nn] - _LF[kk] - _LF[nn - kk])

def lB_scalar(E, T, e0, RES, D):
    """ln of sum_{e>=e0} C(E,e) (T/D)^e (RES/D)^(E-e)."""
    if e0 > E: return -math.inf
    if T == 0: return E * math.log(RES / D) if e0 == 0 else -math.inf
    e = np.arange(e0, E + 1)
    v = lC(E, e) + e * math.log(T / D) + (E - e) * math.log(RES / D)
    m = v.max()
    return float(m + np.log(np.exp(v - m).sum()))

def match_tail(t, P, A0, NMB, NK, use_B=True, refine_above=-110.0, want_top=False):
    """Upper bound for Pr[t(pi) >= t] (natural number returned as (ln bound)); P pads, reserve = A0 words."""
    R = 16 * A0; SP = P - R; NP = P // 16 - A0
    RES = R - R // 128; ALLOWED = P - P // 128
    NK = min(NK, NMB)
    logs = []          # list of arrays of ln terms
    best = (-math.inf, None)
    jmax_all = 8 * NK
    j = np.arange(0, jmax_all + 1, dtype=np.int64)[None, :]          # shape (1, J)
    cj = (j + 7) // 8
    lCj = lC(8 * NMB, j)
    for i in range(0, NP + 1):
        # need |T| = i + j + h - t >= 16 i  -> j + h >= 15 i + t ; max of j + h is 8 NK + NMB
        if 15 * i + t > jmax_all + NMB: break
        h = np.arange(0, NMB + 1, dtype=np.int64)[:, None]          # shape (H, 1)
        T = i + j + h - t
        ok = (T >= 16 * i) & (T <= SP) & (T >= 0) & (cj + h <= NMB)
        if not ok.any(): continue
        E = 16 * j + 128 * h
        e0 = np.maximum(0, 2 * T - 16 * i)
        ok &= (e0 <= E)
        lcount = float(lC(NP, i)) + lCj + lC(NMB - cj, h) + lC(SP - 16 * i, T - 16 * i)
        base = np.minimum(1.0, (RES + np.maximum(T, 0)) / ALLOWED)
        lA = E * np.log(base)
        lt = np.where(ok, lcount + np.minimum(lA, 0.0), -np.inf)
        if use_B:
            idx = np.argwhere(lt > refine_above)
            for (hh, jj) in idx:
                Tv = int(T[hh, jj]); Ev = int(E[hh, jj]); D = ALLOWED - min(int(jj) + int(hh), NMB) + 1
                b = lB_scalar(Ev, Tv, int(e0[hh, jj]), RES, D)
                lt[hh, jj] = lcount[hh, jj] + min(float(lA[hh, jj]), b, 0.0)
        m = float(lt.max())
        if m > -math.inf:
            logs.append((m, float(np.exp(lt - m).sum())))
            if m > best[0]:
                hh, jj = np.unravel_index(int(lt.argmax()), lt.shape); best = (m, (i, int(jj), int(hh)))
    if not logs: return (-math.inf, best) if want_top else -math.inf
    M = max(m for m, _ in logs)
    tot = sum(s * math.exp(m - M) for m, s in logs)
    res = M + math.log(tot) + 1e-6
    return (res, best) if want_top else res

def profile_params(n, data, P, fs, q0, q1, hp=2, lp1=2):
    N = 1 << n; start = N - data; fb = start - start % 128
    PB = P // 128; NMB = (N - fb) // 128; NBLK = N // 128
    nsl_ch = hp + sum(fs[:4]); nu = nsl_ch + q0; A0 = nu + 1; R = 16 * A0
    nb_ch = nsl_ch + lp1 + sum(fs[4:7]); dl = nb_ch + q0 + q1
    KU = list(range(PB)) + list(range(fb // 128, NBLK))
    return dict(N=N, start=start, fb=fb, PB=PB, NMB=NMB, NBLK=NBLK, nsl_ch=nsl_ch, nu=nu, A0=A0, R=R, nb_ch=nb_ch,
                dl=dl, KU=KU, zero=fb - P)

if __name__ == "__main__":
    # self-test against the published stand-in tails (hyb-inherit.md 6.2, certificate):
    # P = 2048, A0 = 62, NMB = 236, NK = 92:  log2 p_1 = -5.8255, p_2 = -12.6548, p_8 = -61.9220, p_11 = -89.3227, p_14 = -117.7784
    for t, ref in ((1, -5.8255), (2, -12.6548), (8, -61.9220), (11, -89.3227), (14, -117.7784)):
        v = match_tail(t, 2048, 62, 236, 92) / math.log(2)
        print("stand-in 2,048 pads t=%2d: log2 p_t <= %.4f (certificate %.4f) diff %+.4f" % (t, v, ref, v - ref)); sys.stdout.flush()
    for t, ref in ((1, -10.9832), (8, -103.1863), (14, -190.1728)):
        v = match_tail(t, 2560, 62, 236, 92) / math.log(2)
        print("stand-in 2,560 pads t=%2d: log2 p_t <= %.4f (certificate %.4f) diff %+.4f" % (t, v, ref, v - ref)); sys.stdout.flush()
