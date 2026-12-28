import sys; sys.path.insert(0,'/tmp/claude-0/s/819529963963/scratchpad/rp/system/scripts')
from cert_p import *
CIRC=[("3,692",13,3692),("30,916",16,30916),("34,525",16,34525),("51,931",16,51931),("62,280",16,62280),("69,332",17,69332),("100,656",17,100656),("114,581",17,114581)]
SL={16:108,17:110}; VIEW={13:1311,16:1410,17:1926}; NU={13:80,16:63,17:64}
def one(PAD,RES,logn,data):
    N=1<<logn
    if data+PAD>N: return None,"layout: data + PAD > N (message would double)"
    if VIEW[logn]>PAD: return None,"Policy::new: view_count > PAD"
    NMB=-(-data//128); SP=PAD-RES; CAND=SP-SP//128
    if NMB>CAND: return None,f"Policy::new: {NMB} blocks > {CAND} candidates per lane"
    if RES//16<NU[logn]: return None,f"reserve words {RES//16} < nu = {NU[logn]}"
    kmax=NMB if logn==13 else min(NMB,SL[logn]-PAD//128)
    PW=PAD//16; rw=RES//16
    groups=(PW-rw)+8*kmax+(NMB-kmax)
    c=cert(PAD,RES,NMB,kmax)
    return c['log2'],f"kmax={kmax} groups={groups} SP={SP} free={SP-groups} lead={c['lead'][1]}"
print("== A. scan of (PAD, reserve): log2 of the Theorem-P certificate per circuit (kmax = what the requirement system needs: all blocks at 2^13, slices - PAD/128 at 2^16 / 2^17)",flush=True)
for RES in (1280,1024,1152,1408):
    for PAD in range(2048,3201,128):
        row=[]; worst=-1e9; fails=[]
        for name,logn,data in CIRC:
            v,info=one(PAD,RES,logn,data)
            if v is None: row.append(f"{name}: FAIL ({info})"); fails.append(name)
            else:
                row.append(f"{name}: {v:.2f} ({info})"); worst=max(worst,v)
        print(f"PAD={PAD} RES={RES}: worst over passing circuits {worst:.3f}; not passing: {fails}",flush=True)
        for r in row: print("     ",r,flush=True)
