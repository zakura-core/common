import sys; sys.path.insert(0,'/tmp/claude-0/s/819529963963/scratchpad/rp/system/scripts')
from cert_p import *
# 1. reproduce the table of rs-mixer.md 5.1 (PAD 3072; rw = 64 and 80; the note's kmax)
T=[("3,692",29,29,-325.928,-319.956),("30,916",242,128,-319.801,-313.829),("34,525",270,128,-319.485,-313.513),("51,931",406,128,-318.308,-312.336),("62,280",487,128,-317.783,-311.811),("69,332",542,96,-317.474,-311.502),("100,656",787,96,-316.398,-310.426),("114,581",896,96,-316.023,-310.051)]
print("== reproduction of rs-mixer 5.1 (own code): circuit, NMB, kmax, rw=64 [note], rw=80 [note], leading term index, exact leading term, exact sum of all terms with j+h<=6")
for name,NMB,kmax,n64,n80 in T:
    row=[]
    for RES,note in ((1024,n64),(1280,n80)):
        c=cert(3072,RES,NMB,kmax)
        ex,terms=exact_small(3072,RES,NMB,kmax)
        lt=terms[(0,2,0)]
        row.append(f"reserve {RES}: sum 2^{c['log2']:.4f} [note {note}] lead {c['lead'][1]} exact (0,2,0) term 2^{l2fr(lt):.4f}, exact small-sum 2^{l2fr(ex):.4f}")
    print(f"{name:8s} NMB={NMB:4d} kmax={kmax:3d} | "+" | ".join(row),flush=True)
