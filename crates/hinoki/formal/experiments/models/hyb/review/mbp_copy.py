# mbp.py -- matching union bound (row-condition.md section 6; same argument as models/l1/match/mb2.py),
# parametrised by the number of pad words P.  Reserve = the 62 prefix words (pads [0,992)).
#   N = 2^15 words, final lanes 128, pad blocks P/128, mixed blocks NMB, allowed pads per final lane P - P/128,
#   RES = 985 (reserved pads allowed in one final lane: 992 minus the 7 or 8 of that residue), SP = P - 992,
#   NP = P/16 - 62 pad words outside the reserve, NKMAX = 92 (K_mix; an upper bound for every layout used here).
# Float64 log-sum; each total rounded up by a relative 1e-9.
import math, sys
import numpy as np
LF=np.concatenate(([0.0],np.cumsum(np.log(np.arange(1,90001,dtype=float)))))
def lC(n,k):
    n=np.asarray(n,dtype=np.int64); k=np.asarray(k,dtype=np.int64)
    bad=(k<0)|(k>n)|(n<0); kk=np.where(bad,0,k); nn=np.where(bad,0,n)
    return np.where(bad,-np.inf,LF[nn]-LF[kk]-LF[nn-kk])
def lB(i,j,h,t,RES,ALLOWED,NMB):
    T=i+j+h-t; E=16*j+128*h; emin=max(0,2*T-16*i)
    if emin>E: return -math.inf
    D=ALLOWED-min(j+h,NMB)+1
    if T==0: return E*math.log(RES/D)
    e=np.arange(emin,E+1)
    v=lC(E,e)+e*math.log(T/D)+(E-e)*math.log(RES/D)
    m=v.max(); return float(m+np.log(np.exp(v-m).sum()))
def bound(t,RES,SP,NP,NKMAX,ALLOWED,NMB,THR=-420.0):
    NW=8*NMB; NB=NMB; total=0.0; top=[]
    for i in range(0,NP+1):
        for h in range(0,NB+1):
            jmax=min(NW,8*NKMAX,8*(NMB-h)); j=np.arange(0,jmax+1); T=i+j+h-t
            ok=(T>=16*i)&(T<=SP)&(i+j+h>=t)&(T>=0)
            if not ok.any(): continue
            E=16*j+128*h
            lcount=lC(NP,i)+lC(NW,j)+lC(NB,h)+lC(SP-16*i,T-16*i)
            lA=E*np.log(np.minimum(1.0,(RES+np.maximum(T,0))/ALLOWED))
            emin=np.maximum(0,2*T-16*i); ok&=(emin<=E)
            lt=np.where(ok,lcount+np.minimum(lA,0.0),-np.inf)
            for jj in np.nonzero(lt>THR)[0]:
                b=lB(i,int(jj),h,t,RES,ALLOWED,NMB); lt[jj]=lcount[jj]+min(lA[jj],b,0.0)
            m=lt.max()
            if m>-np.inf:
                total+=float(np.exp(lt).sum()); jj=int(lt.argmax()); top.append((float(lt[jj]),i,jj,h))
    top.sort(reverse=True)
    return total*(1+1e-9),top[:3]
def conf(P,data_blocks):
    return dict(RES=985,SP=P-992,NP=P//16-62,NKMAX=92,ALLOWED=P-P//128,NMB=data_blocks)
if __name__=="__main__":
    P=int(sys.argv[1]); NMB=int(sys.argv[2]); ts=[int(x) for x in sys.argv[3].split(",")]
    c=conf(P,NMB)
    print("# P=%d pads, %d mixed blocks, %s"%(P,NMB,c))
    for t in ts:
        tot,top=bound(t,**c)
        l2 = math.log2(tot) if tot>0 else float('-inf')
        print("P=%d t=%2d  bound=%.4e  log2=%9.2f  top(ln term,i,j,h): %s"%(P,t,tot,l2," ".join("%.1f/%d,%d,%d"%x for x in top))); sys.stdout.flush()
