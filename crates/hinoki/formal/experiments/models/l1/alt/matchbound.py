# Union bound over minimal Hall violators for the matching M(pi, K1) (row-condition.md, section 6).
# Left vertices: i pad-words (of 66; neighbours = own 16 pads, all spendable),
#                j mixed words (of NW; 16 edges each), h mixed blocks (of NB; 128 edges each).
# Right: 1056 spendable pads. Reserved pads [0,992); at most 985 of them are allowed in any final lane.
# Minimal violator S: T = N(S), |T| = |S|-1, T contains the 16 i own pads, every mixed edge of S lands in
# reserved or T, and at least e_min = 2|T| - 16 i mixed edges land in T.
#   bound A: ((985+|T|)/2032)^E                      (all edges in reserved u T; hypergeometric <= binomial)
#   bound B: sum_{e>=e_min} C(E,e) (|T|/D)^e (985/D)^(E-e),  D = 2032 - min(j+h,236) + 1
# term = C(66,i) C(NW,j) C(NB,h) C(1056-16i, |T|-16i) * min(A,B,1).
import math, sys
import numpy as np
LF=np.concatenate(([0.0],np.cumsum(np.log(np.arange(1,70001,dtype=float)))))
def lC(n,k):
    n=np.asarray(n,dtype=np.int64); k=np.asarray(k,dtype=np.int64)
    bad=(k<0)|(k>n)|(n<0); kk=np.where(bad,0,k); nn=np.where(bad,0,n)
    out=LF[nn]-LF[kk]-LF[nn-kk]
    return np.where(bad,-np.inf,out)
THR=-200.0
RES=985; ALLOWED=2032; SP=1056; NP=66
def lB(i,j,h,t=1):
    T=i+j+h-t; E=16*j+128*h; emin=max(0,2*T-16*i)
    if emin>E: return -math.inf
    D=ALLOWED-min(j+h,236)+1
    if T==0: return E*math.log(RES/D)
    e=np.arange(emin,E+1)
    v=lC(E,e)+e*math.log(T/D)+(E-e)*math.log(RES/D)
    m=v.max(); return float(m+np.log(np.exp(v-m).sum()))
def bound(NW,NB,NK=None,t=1):
    # NK: if given, the left side comes from some K1 with at most NK mixed blocks out of 236:
    #     j <= 8 NK words (chosen among all NW = 8*236), and h <= 236 - ceil(j/8) blocks.
    total=0.0; top=[]; nref=0
    for i in range(0,NP+1):
        for h in range(0,NB+1):
            jmax = NW if NK is None else min(NW, 8*NK, 8*(236-h))
            j=np.arange(0,jmax+1)
            T=i+j+h-t
            ok=(T>=16*i)&(T<=SP)&(i+j+h>=t)&(T>=0)
            if not ok.any(): continue
            E=16*j+128*h
            lcount=lC(NP,i)+lC(NW,j)+lC(NB,h)+lC(SP-16*i,T-16*i)
            lA=E*np.log(np.minimum(1.0,(RES+np.maximum(T,0))/ALLOWED))
            emin=np.maximum(0,2*T-16*i)
            ok&=(emin<=E)
            lt=np.where(ok,lcount+np.minimum(lA,0.0),-np.inf)
            idx=np.nonzero(lt>THR)[0]
            for jj in idx:
                nref+=1
                b=lB(i,int(jj),h,t)
                lt[jj]=lcount[jj]+min(lA[jj],b,0.0)
            tv=np.exp(np.minimum(lt,50))
            total+=float(tv.sum())
            if tv.max()>0:
                jj=int(tv.argmax()); top.append((float(tv[jj]),i,jj,h))
    top.sort(reverse=True)
    return total,top[:8],nref
if __name__=="__main__":
    # P[deficiency >= t]: minimal S with |N(S)| = |S| - t, every vertex of N(S) has >= 2 neighbours in S.
    for t in [1,2,3,5,7,8,10,12,13,14,15]:
        for name,NW,NB,NK in [("fixed K1 (91 mixed blocks)",8*91,236-91,None),("all K1 with <= 91 mixed blocks",8*236,236,91)]:
            tot,top,nref=bound(NW,NB,NK,t)
            print("t=%2d  %-32s union bound = %.4e  log2 = %8.2f  refined %d   top (term,i,j,h): %s"%(t,name,tot,math.log2(tot),nref," ".join("%.2e/%d,%d,%d"%x for x in top[:3])))
            sys.stdout.flush()
