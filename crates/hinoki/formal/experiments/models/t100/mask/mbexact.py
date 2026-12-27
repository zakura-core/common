# mbexact.py -- exact rationals for the matching side at pad sizes 2048, 2560, 3072, 4096.
# (1) residue counts of the two reserves, RES = max over lanes of reserved pads a lane may draw;
# (2) exact law of the number of spendable pads of a mixed word (coordinates of a word lie in 16 distinct final lanes;
#     the draw of a coordinate is marginally uniform on the ALLOWED pads of its lane; lanes are independent), hence
#     the exact expected number of dead words E_dead; Pr[some dead word] is in [E_dead - E_pairs, E_dead];
# (3) the leading terms of the union bound of mbm.py recomputed in exact rationals (as l1/match/mbcheck.py).
from fractions import Fraction as Fr
from math import comb, log2
import json
def reserve(name,P):
    r=[0]*P
    if name=="F":
        for p in range(992): r[p]=1
    else:
        for a in range(37):
            for l in range(16): r[16*a+l]=1
        for a in range(37,51):
            for l in (0,1,2,4,8): r[16*a+l]=1
    return r
def l2(x): return log2(float(x)) if x>0 else float("-inf")
out={}
for P,NMB in ((2048,236),(2560,236),(3072,232),(4096,224)):
    B=P//128; ALLOWED=P-B
    for name,w0 in (("F",62),("F'",51)):
        r=reserve(name,P); rho=sum(r)
        cnt=[sum(r[p] for p in range(lam,P,128)) for lam in range(128)]
        resl=[rho-c for c in cnt]; RES=max(resl)
        # exact law of spendable pads of a word with a mod 8 = lp
        dist=[Fr(0)]*17
        for lp in range(8):
            d=[Fr(1)]
            for l in range(16):
                q=Fr(resl[16*lp+l],ALLOWED)   # reserved
                nd=[Fr(0)]*(len(d)+1)
                for k,v in enumerate(d): nd[k]+=v*q; nd[k+1]+=v*(1-q)
                d=nd
            for k in range(17): dist[k]+=d[k]*NMB     # NMB words of each residue class
        Edead=dist[0]
        # second moment bound: pairs of dead words: <= (max per-word prob computed with denominators ALLOWED-1)^2 * C(NW,2)
        pw=max(Fr(RES,ALLOWED-1)**16 for _ in (0,)); Epairs=comb(8*NMB,2)*pw*pw
        NP=P//16-w0; SP=P-rho; NW=8*NMB
        def term(i,j,h,t):
            T=i+j+h-t; E=16*j+128*h
            if T<16*i or T<0 or T>SP: return Fr(0)
            emin=max(0,2*T-16*i)
            if emin>E: return Fr(0)
            c=comb(NP,i)*comb(NW,j)*comb(NMB,h)*comb(SP-16*i,T-16*i)
            A=min(Fr(1),Fr(RES+T,ALLOWED))**E
            D=ALLOWED-min(j+h,NMB)+1
            Bq=sum(comb(E,e)*Fr(T,D)**e*Fr(RES,D)**(E-e) for e in range(emin,E+1))
            return c*min(A,Bq,Fr(1))
        lead={}
        for t in (1,2,3):
            tot=Fr(0)
            for i in range(0,2):
                for j in range(0,t+3):
                    for h in range(0,2):
                        if i+j+h<t: continue
                        tot+=term(i,j,h,t)
            lead[t]=tot
        for t in ((6,7) if name=="F'" else (13,14,15)): lead[t]=term(0,t,0,t)
        print("P=%d reserve %s: |R|=%d residue counts min %d max %d -> RES=%d ALLOWED=%d SP=%d pad-word vertices %d mixed words %d NKMAX %d"%(P,name,rho,min(cnt),max(cnt),RES,ALLOWED,SP,NP,NW,108-min(B,28)))
        print("   exact E[dead words] = %.6e = 2^%.3f ; pairs <= 2^%.1f ; union-bound leading terms:"%(float(Edead),l2(Edead),l2(Epairs))," ".join("t=%d: %.4e (2^%.2f)"%(t,float(v),l2(v)) for t,v in lead.items()))
        print("   expected mixed words with k spendable pads, k=0..6:"," ".join("%.4e"%float(dist[k]) for k in range(7)))
        out["%d%s"%(P,name)]=dict(Edead=float(Edead),dist=[float(x) for x in dist])
json.dump(out,open("mbexact.json","w"))
