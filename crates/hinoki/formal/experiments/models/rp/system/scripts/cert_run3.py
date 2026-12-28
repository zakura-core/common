import sys; sys.path.insert(0,'/tmp/claude-0/s/819529963963/scratchpad/rp/system/scripts')
from cert_p import *
# B. PAD = 3072, reserve 1280: certificate as a function of the number of mixed blocks (data size), per N
print("== B. PAD 3072, reserve 1280: certificate against the data size (mixed blocks NMB), requirement system of the pinned profile",flush=True)
for logn,kap,maxB,lst in ((13,None,40,[1,8,16,29,35,40]),(16,84,488,[84,100,242,400,487,488]),(17,86,1000,[86,200,542,896,950,980,1000])):
    for NMB in lst:
        kmax=NMB if kap is None else min(kap,NMB)
        c=cert(3072,1280,NMB,kmax)
        groups=112+8*kmax+(NMB-kmax)
        print(f"N=2^{logn} NMB={NMB:5d} (data <= {128*NMB}): kmax={kmax} groups={groups} free={1792-groups}: log2 p_priv = {c['log2']:.3f} lead={c['lead'][1]}",flush=True)
# C. hypothetical: how many groups can the 1,792 selectable pads carry before the certificate degrades? (2^17-type system, kmax = 86)
print("== C. beyond the layout limit (hypothetical NMB at kmax = 86; N = 2^18 would allow up to 1778 blocks under P_80)",flush=True)
for NMB in (1100,1200,1300,1400,1500,1600,1700,1778):
    c=cert(3072,1280,NMB,86)
    groups=112+8*86+(NMB-86)
    print(f"NMB={NMB}: groups={groups} free={1792-groups}: log2 p_priv = {c['log2']:.3f} lead={c['lead'][1]}",flush=True)
