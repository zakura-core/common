# Reviewer's exact-rational tail for Theorem KS (one graph, pad words + all mixed words)
from fractions import Fraction as Fr
from math import comb, log2
import sys
P=int(sys.argv[1]); R=1296; NW=232; NP=P//16-81; SP=P-R; AL=P-P//128; RES=R-R//128
def log2fr(fr):
    n,d=fr.numerator,fr.denominator
    sn=max(0,n.bit_length()-300); sd=max(0,d.bit_length()-300)
    return log2((n>>sn)/(d>>sd))+sn-sd
for t in range(1,15):
    tot=Fr(0)
    for i in range(0,NP+1):
        for j in range(0,NW+1):
            tau=i+j-t
            if i+j==0 or tau<16*i or tau>SP: continue
            base=Fr(RES+tau,AL)
            pr=Fr(1) if base>=1 else base**(16*j)
            tot+=comb(NP,i)*comb(NW,j)*comb(SP-16*i,tau-16*i)*pr
    print(P,t,"%.4f"%log2fr(tot),flush=True)
