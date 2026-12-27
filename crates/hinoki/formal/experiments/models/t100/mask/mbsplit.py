# mbsplit.py -- LEAD ONLY (a mixer-rule change, not the current code): the mixer draws only from the pads [MIXLO, P),
# so that no mixed coordinate lands on a reserved pad (the reserves of Theorems F, F' lie in the words a < 62 < MIXLO/16).
# Same union bound as mbm.py with RES = 0 (entered as 1e-200), ALLOWED = (P - MIXLO) * 127/128.
import math, sys
from mbm import bound
for P,NMB,MIXLO in ((3072,232,1024),(4096,224,1024),(2560,236,1024),(4096,224,2048)):
    B=P//128; AL=(P-MIXLO)-(P-MIXLO)//128
    for res,rho,w0 in (("F",992,62),("F'",662,51)):
        for t in (1,2,3):
            tot,top,nref=bound(t,RES=1e-200,SP=P-rho,NP=P//16-w0,NKMAX=108-min(B,28),ALLOWED=AL,NMB=NMB)
            print("P=%d mixing pads [%d,%d) reserve %s t=%d: bound=%.3e log2=%.1f top(term,i,j,h): %s"%(P,MIXLO,P,res,t,tot,math.log2(tot) if tot>0 else float('-inf')," ".join("%.2e/%d,%d,%d"%x for x in top[:3]))); sys.stdout.flush()
