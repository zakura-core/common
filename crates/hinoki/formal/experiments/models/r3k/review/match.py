# Reviewer's own matching union bound (float64 cross-check, bound A only, loose count).
# p_t = sum_{i,j,h} C(NP,i) C(8*NMB,j) C(NMB-ceil(j/8),h) C(SP-16i, tau-16i) min(1,((RES+tau)/ALLOWED)^E)
# tau = i+j+h-t, 16i <= tau <= SP, 2tau-16i <= E=16j+128h, j <= 8*kappa
import sys, numpy as np
LF=np.concatenate(([0.0],np.cumsum(np.log2(np.arange(1,200001,dtype=np.float64)))))
L2=np.log(2.0)
def lC(n,k):
    n=np.asarray(n); k=np.asarray(k)
    bad=(k<0)|(k>n); kk=np.where(bad,0,k); nn=np.where(bad,0,n)
    return np.where(bad,-np.inf,LF[nn]-LF[kk]-LF[nn-kk])
def tails(P,R,NMB,kappa,tmax=16,wordsonly=False):
    NP=P//16-R//16; SP=P-R; ALLOWED=P-P//128; RES=R-R//128
    res={}
    hs=np.arange(0,NMB+1)
    for t in range(1,tmax+1):
        mx=-np.inf; acc=[]
        for i in range(0,NP+1):
            ci=float(lC(NP,i))
            jmax=8*min(kappa,NMB)
            for j in range(0,jmax+1):
                if wordsonly: h=np.array([0])
                else: h=hs[:NMB-(j+7)//8+1]
                tau=i+j+h-t
                E=16*j+128*h
                ok=(tau>=16*i)&(tau<=SP)&(2*tau-16*i<=E)&((i+j+h)>0)
                if not ok.any(): continue
                h2=h[ok]; tau2=tau[ok]; E2=E[ok]
                lA=np.minimum(0.0,E2*np.log2((RES+tau2)/ALLOWED))
                term=ci+float(lC(8*NMB,j))+lC(NMB-(j+7)//8,h2)+lC(SP-16*i,tau2-16*i)+lA
                acc.append(term)
        a=np.concatenate(acc); m=a.max()
        res[t]=m+np.log2(np.sum(np.exp2(a-m)))
    return res
if __name__=="__main__":
    P,R,NMB,kappa=map(int,sys.argv[1:5]); tm=int(sys.argv[5]) if len(sys.argv)>5 else 14
    w=len(sys.argv)>6
    r=tails(P,R,NMB,kappa,tm,w)
    print(P,R,NMB,kappa,"words-only" if w else "", " ".join("p%d=%.4f"%(t,r[t]) for t in sorted(r)))
