# scan.py -- Theorem L0+(profile) for every pinned circuit and pad count (own formula; see notes section 3).
#   python3 scan.py <P_lo> <P_hi> <step> [name-filter ...]
# Profile tables: what the real Policy::new printed (logs/policy.log and the x4-policy runs in the notes).
import sys, math
from fractions import Fraction as Fr
from math import comb, log2
import mb

Q = 2**128
RHO = Fr(1, Q - 1)
# (fold samples, q0, q1, view_count) of the 6-8~14-10 ladder with recursive_k = 3, query_grinding 18, by packed_log
LAD68 = {15: ([6, 6, 5, 5, 5, 5, 5], 37, 28, 1136), 16: ([6, 6, 6, 5, 5, 5, 5], 38, 28, 1410),
         17: ([6, 6, 6, 6, 6, 5, 5], 38, 28, 1926), 18: ([6, 6, 6, 6, 6, 6, 5], 38, 28, 2952)}
# 4-7~12-11, recursive_k = 3, query_grinding 13
LAD47 = {13: ([5] * 7, 58, 33, 1311), 14: ([5] * 7, 58, 34, 1382), 15: ([5] * 7, 58, 34, 1510)}
CIRCUITS = [  # name, data_words, shape.log_packed_len (minimum packed_log), ladder table
    ("IronwoodJoinSplit<2> (pinned Recovery key)", 30916, 15, LAD68),
    ("OrchardRecovery", 34525, 16, LAD68),
    ("SaplingRecovery", 51931, 16, LAD68),
    ("payment, first key", 62280, 16, LAD68),
    ("IronwoodJoinSplit<5>", 69332, 17, LAD68),
    ("payment, second key", 100656, 17, LAD68),
    ("key-switch validity", 114581, 17, LAD68),
    ("key-switch authorization", 3692, 13, LAD47),
    ("unit-test stand-in", 30100, 15, LAD68),
]
def ceil_log2(x): return (x - 1).bit_length()
def l2(x): return log2(x) if x > 0 else float("-inf")
def lg(fr):
    """log2 of a positive Fraction without float overflow."""
    if fr <= 0: return float("-inf")
    return (fr.numerator.bit_length() - fr.denominator.bit_length()) + log2((fr.numerator / (1 << fr.numerator.bit_length())) / (fr.denominator / (1 << fr.denominator.bit_length())))

def l0plus(name, data, minlog, lad, P, verbose=True):
    n = max(minlog, ceil_log2(data + P))
    if n not in lad: return dict(ok=False, why="N = 2^%d outside the range of the ladder table / Policy" % n, n=n)
    fs, q0, q1, vc = lad[n]
    pp = mb.profile_params(n, data, P, fs, q0, q1)
    N = pp["N"]; rows0 = (N << (6 if lad is LAD68 else 4)) >> 4
    out = dict(n=n, **{k: pp[k] for k in ("fb", "NMB", "nu", "A0", "R", "dl", "zero", "PB")})
    fail = []
    # Policy::new / Layout::visit
    if pp["fb"] < P: fail.append("Layout::visit refuses (first_block %d < pads %d)" % (pp["fb"], P))
    if vc > P: fail.append("Policy::new refuses (view_count %d > pads)" % vc)
    if -(-data // 128) > P - P // 128: fail.append("Policy::new refuses (blocks > hidden pads per lane)")
    # (P1) chosen sources exist
    if min(fs[:4]) < 2 or fs[4] < 3: fail.append("(P1) fewer DEEP points than chosen sources")
    # (P2) reserve fits
    if pp["R"] > P: fail.append("(P2) reserve 16*%d = %d > pads" % (pp["A0"], pp["R"]))
    # (P3) K' exists
    KU = pp["KU"]; dl = pp["dl"]
    if len(KU) < dl: fail.append("(P3) |K_U| = %d < del = %d: no K', Lemma 5.1 unavailable" % (len(KU), dl))
    NK = min(dl, pp["NMB"])   # safe count: no claim on the rank of D1 on the pad blocks
    NP = P // 16 - pp["A0"]; SP = P - pp["R"]
    left = NP + 8 * NK + max(0, pp["NMB"] - NK)
    out.update(NK=NK, NP=NP, SP=SP, left=left, KUlen=len(KU))
    if left > SP: fail.append("(P4) counting: left side %d > %d spendable pads (deficiency >= %d for every pi)" % (left, SP, left - SP))
    if fail:
        out.update(ok=False, why="; ".join(fail)); return out
    twist = 2 * 16 + fs[0] * 8 + fs[1] * 4 + fs[2] * 2 + fs[3]
    degA = (pp["nu"] - 1) * twist
    kmax = KU[dl - 1]; degB7 = kmax * 60
    cP = degA + degB7 + 39 + 15 + 18 + 14 + 2
    nun = rows0 - q0
    degED = (fs[1] * 4 + fs[2] * 2) * (pp["A0"] - 1); unt = 2 + fs[0] + fs[3]
    PED = Fr(degED * nun + unt * rows0 + comb(unt, 2), Q)
    nc = vc + q1 - 14; k = nc + 13 + 16
    Q1 = Fr(nun * (k + 13), Q - 1); Q2 = Fr(nun * comb(k + 13, 2), (Q - 1) ** 2)
    tails = {}
    for t in (10, 11, 14):
        ln = mb.match_tail(t, P, pp["A0"], pp["NMB"], NK)
        tails[t] = min(0.0, ln / math.log(2))
    def fr2(e):   # 2^e rounded UP to a rational
        if e >= 0: return Fr(1)
        if e < -3000: return Fr(1, 2 ** 3000)
        m = math.ceil(2 ** (e - math.floor(e)) * 2 ** 52) + 1
        return Fr(m, 2 ** 52) * Fr(2) ** math.floor(e)
    p10, p11, p14 = fr2(tails[10]), fr2(tails[11]), fr2(tails[14])
    bias = 1 + Fr(1, 2 ** 35)
    chall = Fr(cP) * RHO
    rest = bias * (p14 + PED * p11 + 2 * Q1 * p10 + 4 * Q2)
    tot = chall + rest
    out.update(ok=True, degA=degA, kmax=kmax, degB7=degB7, cP=cP, PED=lg(PED), Q1=lg(Q1), p10=tails[10], p11=tails[11], p14=tails[14],
               chall=lg(chall), rest=lg(rest), total=lg(tot), nun=nun, k=k)
    return out

if __name__ == "__main__":
    lo, hi, step = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); sel = sys.argv[4:]
    for (name, data, minlog, lad) in CIRCUITS:
        if sel and not any(s in name for s in sel): continue
        print("== %s: data_words %d, minimum packed_log %d" % (name, data, minlog)); sys.stdout.flush()
        for P in range(lo, hi + 1, step):
            r = l0plus(name, data, minlog, lad, P)
            if not r["ok"]:
                print("  P=%5d N=2^%s : NO BOUND: %s%s" % (P, r.get("n"), r["why"], "" if "NMB" not in r else " [first_block %d, zero %d, mixed blocks %d, nu %d, reserve %d, del %d, |K_U| %d, left %d, spendable %d]" % (r["fb"], r["zero"], r["NMB"], r["nu"], r["R"], r["dl"], r.get("KUlen", -1), r.get("left", -1), r.get("SP", -1))))
            else:
                print("  P=%5d N=2^%d : first_block %d zero %d mixed %d | nu %d reserve %d spendable %d left %d | del %d |K_U| %d kmax %d | deg(A) %d deg(B7) %d c_P %d -> 2^%.3f | log2 p_10 %.2f p_11 %.2f p_14 %.2f ; Pr[E_D] 2^%.2f ; Q_1 2^%.2f | rest 2^%.2f | TOTAL 2^%.3f %s"
                      % (P, r["n"], r["fb"], r["zero"], r["NMB"], r["nu"], r["R"], r["SP"], r["left"], r["dl"], r["KUlen"], r["kmax"], r["degA"], r["degB7"], r["cP"], r["chall"],
                         r["p10"], r["p11"], r["p14"], r["PED"], r["Q1"], r["rest"], r["total"], "<= 2^-100" if r["total"] <= -100 else "ABOVE 2^-100"))
            sys.stdout.flush()
