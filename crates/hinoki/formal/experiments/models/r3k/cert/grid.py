# grid.py -- run cert_match over circuits x pad counts x K_mix caps x count modes; certified log2 p_t
import subprocess, sys, os, json
from sum_hist import load, log2up
from prof import CIRC, PROF, ceil_log2
MODES = {0: "loose", 1: "unif", 2: "fixed"}
os.makedirs("out", exist_ok=True)
res = {}
sel = sys.argv[1:]
for name, pl, data in CIRC:
    for P in (2048, 2560, 3072, 3584, 4096):
        n = max(pl, ceil_log2(data + P)); N = 1 << n
        start = N - data; fb = start - start % 128
        nu, dl, q1 = PROF[n]; R = 16 * (nu + 1); NMB = (N - fb) // 128
        hdr = "== %s  P=%d  N=2^%d  first_block=%d  NMB=%d  R=%d SP=%d NP=%d" % (name, P, n, fb, NMB, R, P - R, P // 16 - nu - 1)
        if fb < P: print(hdr, " Layout::visit refuses (first_block < P)"); continue
        RES = R - R // 128
        kms = [("safe", min(dl, NMB)), ("padrank", min(dl - min(P // 128, q1), NMB))]
        if n == 13: kms = [("all", NMB)]
        print(hdr); sys.stdout.flush()
        for kn, KM in kms:
            left = P // 16 - nu - 1 + 8 * KM + NMB - KM
            if left - (P - R) >= 16:
                print("   K_mix<=%3d (%-7s) left %4d/%4d  NO saturating matching: deficiency >= %d for EVERY pi (counting), Pr[def >= t] = 1 for t <= 16" % (KM, kn, left, P - R, left - (P - R))); continue
            for m in (0, 1, 2):
                tag = "%s_P%d_%s_%s" % (name.split()[0].replace("<", "").replace(">", "") + str(data), P, kn, MODES[m])
                fn = "out/%s.bin" % tag
                if not os.path.exists(fn):
                    subprocess.check_call(["./cert_match", "tables.bin", str(P), str(R), str(RES), str(NMB), str(KM), str(m), "16", fn])
                meta, out = load(fn)
                vals = {t: (None if out[t][0] is None else log2up(out[t][0])) for t in out}
                res[tag] = dict(name=name, P=P, n=n, NMB=NMB, R=R, KM=KM, kn=kn, mode=MODES[m], left=left, SP=P - R, p=vals,
                                best={t: out[t][1] for t in out})
                def s(t):
                    v = vals[t]
                    return "  vacuous" if v is None or v >= 0 else "%9.2f" % v
                b = out[14][1]
                print("   K_mix<=%3d (%-7s) left %4d/%4d  %-5s  log2 p_t<=  t=1 %s  2 %s  10 %s  11 %s  13 %s  14 %s   top14 (i,j,h,T)=(%d,%d,%d,%d)"
                      % (KM, kn, left, P - R, MODES[m], s(1), s(2), s(10), s(11), s(13), s(14), b[1], b[2], b[3], b[4]))
                sys.stdout.flush()
json.dump(res, open("grid.json", "w"), indent=0)
