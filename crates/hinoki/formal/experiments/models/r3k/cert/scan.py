# scan.py -- smallest block-aligned pad count per circuit for which the certified tail (unif count, K_mix <= del) is small
import subprocess, sys, os
from sum_hist import load, log2up
from prof import CIRC, PROF, ceil_log2
os.makedirs("out_scan", exist_ok=True)
for name, pl, data in CIRC[:7]:
    for P in range(2048, 3072 + 1, 128):
        n = max(pl, ceil_log2(data + P)); N = 1 << n; start = N - data; fb = start - start % 128
        nu, dl, q1 = PROF[n]; R = 16*(nu+1); NMB = (N - fb)//128; KM = min(dl, NMB); RES = R - R//128
        if fb < P: print("%-40s P=%d visit refuses" % (name, P)); continue
        left = P//16 - nu - 1 + 8*KM + NMB - KM; SP = P - R
        if left > SP: print("%-40s P=%4d N=2^%d left %4d > %4d spendable: deficiency >= %d for every pi" % (name, P, n, left, SP, left - SP)); sys.stdout.flush(); continue
        for m, mn in ((1, "unif"), (2, "fixed")):
            fn = "out_scan/%s_%d_%s.bin" % (name.split()[0].replace("<","").replace(">","") + str(data), P, mn)
            if not os.path.exists(fn):
                subprocess.check_call(["./cert_match", "tables.bin", str(P), str(R), str(RES), str(NMB), str(KM), str(m), "16", fn])
            meta, out = load(fn)
            v = {t: (None if out[t][0] is None else log2up(out[t][0], 2)) for t in out}
            s = lambda t: " vacuous" if v[t] is None or v[t] >= 0 else "%8.2f" % v[t]
            print("%-40s P=%4d N=2^%d left %4d/%4d K_mix<=%d %-5s p_10 %s p_11 %s p_13 %s p_14 %s" % (name, P, n, left, SP, KM, mn, s(10), s(11), s(13), s(14))); sys.stdout.flush()
