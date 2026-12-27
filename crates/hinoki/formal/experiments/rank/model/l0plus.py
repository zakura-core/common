# l0plus.py -- the constants and the bound of Theorem L0+ (notes/t100-lvl0.md section 6) for an arbitrary
# compact profile with 16 level-0 lanes and 8 level-1 lanes, as re-derived in hyb-scope.md section 4.
#   usage: python3 l0plus.py <mbp.py directory>
# Field terms in exact rationals; the matching tails p_t by the union bound of
# models/t100/lvl0/mbp.py (float64 log-sums, imported unchanged) with the parameters of the profile.
import sys, math
from fractions import Fraction as Fr
from math import comb, log2
sys.path.insert(0, sys.argv[1] if len(sys.argv) > 1 else ".")
import mbp
Q = 2**128
def l2(x): return log2(float(x)) if x > 0 else float("-inf")

import numpy as np, os
SAFE = os.environ.get("L0PLUS_SAFE") == "1"; ONLYP = os.environ.get("L0PLUS_PADS"); NOFIX = os.environ.get("L0PLUS_NOFIX") == "1"
def bound_fixed(t, RES, SP, NP, NK, ALLOWED, NMB, THR=-420.0):
    """The union bound of mbp.bound for ONE fixed K_mix of exactly NK mixed blocks (no union over K_mix):
    S has i of the NP pad words outside the reserve, j of the 8*NK words of K_mix, h of the NMB-NK other mixed blocks."""
    NW = 8 * NK; NB = NMB - NK; total = 0.0; top = []
    for i in range(0, NP + 1):
        for h in range(0, NB + 1):
            j = np.arange(0, NW + 1); T = i + j + h - t
            ok = (T >= 16 * i) & (T <= SP) & (i + j + h >= t) & (T >= 0)
            if not ok.any(): continue
            E = 16 * j + 128 * h
            lcount = mbp.lC(NP, i) + mbp.lC(NW, j) + mbp.lC(NB, h) + mbp.lC(SP - 16 * i, T - 16 * i)
            lA = E * np.log(np.minimum(1.0, (RES + np.maximum(T, 0)) / ALLOWED))
            emin = np.maximum(0, 2 * T - 16 * i); ok &= (emin <= E)
            lt = np.where(ok, lcount + np.minimum(lA, 0.0), -np.inf)
            for jj in np.nonzero(lt > THR)[0]:
                b = mbp.lB(i, int(jj), h, t, RES, ALLOWED, NMB); lt[jj] = lcount[jj] + min(lA[jj], b, 0.0)
            m = lt.max()
            if m > -np.inf:
                total += float(np.exp(np.minimum(lt, 700.0)).sum()); jj = int(lt.argmax()); top.append((float(lt[jj]), i, jj, h))
    top.sort(reverse=True)
    return total * (1 + 1e-9), top[:3]

def profile(name, n, data, P, fs, q0, q1, rows0, viewcount, hp=2, lp1=2, tails=(9, 10, 11, 12, 13, 14)):
    N = 1 << n; start = N - data; fb = start - start % 128
    out = dict(name=name, n=n, data=data, P=P)
    PB = P // 128; NMB = (N - fb) // 128; NBLK = N // 128
    nsl_ch = hp + sum(fs[:4]); nsl = nsl_ch + q0; A0 = nsl + 1; R = 16 * A0
    nb_ch = nsl_ch + lp1 + sum(fs[4:]); D1 = nb_ch + q0 + q1
    KU = list(range(PB)) + list(range(fb // 128, NBLK))
    nun = rows0 - q0; nview8 = viewcount + q1; nc = nview8 - 14
    print("== %s: N=2^%d data_words=%d pads=%d | first_block=%d zero_words=%d pad blocks %d mixed blocks %d |K_U|=%d"
          % (name, n, data, P, fb, fb - P, PB, NMB, len(KU)))
    print("   slice vectors: %d challenge + %d positional = %d ; A0 = [0,%d) words = pads [0,%d) ; block slices: %d challenge + %d positional, dim D1 <= %d"
          % (nsl_ch, q0, nsl, A0, R, nb_ch, q0 + q1, D1))
    fail = []
    if fb < P: fail.append("Layout::visit refuses the layout")
    if R > P: fail.append("A0 does not fit in the pads (16*%d > %d)" % (A0, P))
    if min(fs[:4]) < 2 or fs[4] < 3: fail.append("fewer DEEP points than chosen sources")
    if len(KU) < D1: fail.append("(B7)/Lemma 5.1: K_U has %d blocks, fewer than dim D1 bound %d (no K')" % (len(KU), D1))
    # degrees
    twist = hp * 16 + fs[0] * 8 + fs[1] * 4 + fs[2] * 2 + fs[3]
    degA = (nsl - 1) * twist
    kmax = KU[D1 - 1] if len(KU) >= D1 else None
    degB7 = kmax * (2 * 16 + 2 * 8 + 3 * 4) if kmax is not None else None
    degED = (fs[1] * 4 + fs[2] * 2) * (A0 - 1); unt = hp + fs[0] + fs[3]
    PED = Fr(degED * nun + unt * rows0 + comb(unt, 2), Q)
    # K_mix: mixed blocks of an information set of D1.  NK = D1 - (pad blocks) is the count of t100-lvl0.md 5.2
    # (it assumes D1 has full rank on the pad blocks); mode "safe" uses NK = dim D1 bound, which needs no such claim.
    padrank = min(PB, q1); NK = D1 - padrank
    if SAFE: NK = D1; padrank = 0
    NP = P // 16 - A0; SP = P - R; RES = R - R // 128; ALLOWED = P - P // 128
    left = NP + 8 * min(NK, NMB) + max(0, NMB - NK)
    print("   (A) degree %d*%d = %d ; (B7): K' = first %d blocks of K_U, largest index %s, degree %s ; E_D: (%d*4+%d*2)*%d = %d per row, Pr[E_D] <= 2^%.2f"
          % (nsl - 1, twist, degA, D1, kmax, degB7, fs[1], fs[2], A0 - 1, degED, l2(PED)))
    print("   matching: reserve %d pads, spendable %d, pad words outside the reserve %d, K_mix <= %d - %d = %d blocks%s, left side <= %d + 8*%d + %d = %d %s"
          % (R, SP, NP, D1, padrank, NK, " (safe count)" if SAFE else "", NP, min(NK, NMB), max(0, NMB - NK), left, "(fits)" if left <= SP else "> spendable pads: NO saturating matching exists"))
    if left > SP and not fail: fail.append("matching: left side %d > %d spendable pads (deficiency >= %d for every pi)" % (left, SP, left - SP))
    if fail:
        for f in fail: print("   FAILS: " + f)
        print("   RESULT %s pads=%d: Theorem L0+ does NOT transfer (%s)" % (name, P, "; ".join(fail)))
        return None
    cP = degA + degB7 + 39 + 15 + 18 + 14 + 2
    conf = dict(RES=RES, SP=SP, NP=NP, NKMAX=min(NK, NMB), ALLOWED=ALLOWED, NMB=NMB)
    res = {}
    for variant in ("all K_mix (as in t100-lvl0.md)", "one fixed K_mix: CONDITIONAL on a position-independent K1, NOT proved")[:1 if NOFIX else 2]:
        p = {0: Fr(1)}
        for t in tails:
            if variant.startswith("all"): tot, top = mbp.bound(t, **conf)
            else: tot, top = bound_fixed(t, RES, SP, NP, min(NK, NMB), ALLOWED, NMB)
            p[t] = Fr(1) if not (tot < 1.0) else Fr(tot)
        print("   matching tails, %s: %s" % (variant, "  ".join("p_%d 2^%.2f" % (t, l2(p[t])) for t in tails)))
        res[variant] = finish(name, P, variant, p, cP, degA, degB7, nun, nc, PED)
    return res

def finish(name, P, variant, p, cP, degA, degB7, nun, nc, PED):
    def pt(t):
        if t <= 0: return Fr(1)
        return p[max(u for u in p if u <= t)]
    k = nc + 13 + 16
    def Qj(j): return Fr(nun * comb(k + 13, j), (Q - 1)**j)
    bias = 1 + Fr(1, 2**35)
    main = sum(pt(14 - j) * Qj(j) for j in range(1, 15))
    ed = PED * pt(11) + sum(pt(11 - j) * Qj(j) for j in range(1, 12))
    tot = Fr(cP, Q - 1) + bias * (pt(14) + main + ed)
    print("      c_P = %d + %d + 39 + 15 + 18 + 14 + 2 = %d -> 2^%.3f ; Q_1 = %d*%d/2^128 = 2^%.2f ; sum_j p_(14-j) Q_j 2^%.2f ; E_D branch 2^%.2f"
          % (degA, degB7, cP, l2(Fr(cP, Q - 1)), nun, k + 13, l2(Qj(1)), l2(main), l2(ed)))
    print("   RESULT %s pads=%d [%s]: Pr[some unopened level-0 row has d_x <= 1] <= 2^%.3f   (challenge 2^%.2f, p_14 2^%.2f, rest 2^%.2f)"
          % (name, P, variant, l2(tot), l2(Fr(cP, Q - 1)), l2(pt(14)), l2(bias * (main + ed))))
    return tot

if __name__ == "__main__":
    f15 = [6, 6, 5, 5, 5, 5, 5]; f16 = [6, 6, 6, 5, 5, 5, 5]; f17 = [6, 6, 6, 6, 6, 5, 5]; f13 = [5] * 7
    profs = [
        ("stand-in (unit test)", 15, 30100, f15, 37, 28, 1 << 17, 1136),
        ("IronwoodJoinSplit<2> (Recovery, pinned key)", 16, 30916, f16, 38, 28, 1 << 18, 1410),
        ("OrchardRecovery", 16, 34525, f16, 38, 28, 1 << 18, 1410),
        ("SaplingRecovery", 16, 51931, f16, 38, 28, 1 << 18, 1410),
        ("payment key A", 16, 62280, f16, 38, 28, 1 << 18, 1410),
        ("IronwoodJoinSplit<5>", 17, 69332, f17, 38, 28, 1 << 19, 1926),
        ("payment key B", 17, 100656, f17, 38, 28, 1 << 19, 1926),
        ("key-switch validity", 17, 114581, f17, 38, 28, 1 << 19, 1926),
        ("key-switch authorization (4-7~12-11)", 13, 3692, f13, 58, 33, 1 << 13, 1311),
        ("test circuit, 22,834 words", 15, 22834, f15, 37, 28, 1 << 17, 1136),
        ("stand-in geometry, 3,072 data words", 15, 3072, f15, 37, 28, 1 << 17, 1136),
        ("user's 30,100 words at N=2^16", 16, 30100, f16, 38, 28, 1 << 18, 1410),
    ]
    for t, ref in ((1, 6.78e-3), (2, 2.29e-5), (7, 2**-62.8)):
        tot, _ = bound_fixed(t, 985, 1056, 66, 91, 2032, 236)
        print("selftest, stand-in, one fixed K1 with 91 mixed blocks, t=%d: %.3e = 2^%.2f (row-condition.md section 6: %.3e)" % (t, tot, l2(tot), ref))
    sel = sys.argv[2:] 
    for P in (2048, 3072):
        if ONLYP and int(ONLYP) != P: continue
        for (name, n, data, fs, q0, q1, rows0, vc) in profs:
            if sel and not any(x in name for x in sel): continue
            if (1 << n) < data + P: print("== %s pads=%d: Policy::new moves to a larger N" % (name, P)); continue
            profile(name, n, data, P, fs, q0, q1, rows0, vc)
            sys.stdout.flush()
