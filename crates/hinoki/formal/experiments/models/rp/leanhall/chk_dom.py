# exact integer check of the domination inequalities used in PrivateReserve.lean
import math, sys, time
n=112; SP=1792; CAND=1778
def chk(NMB,kmax,tau1,eps=400,kF=None):
    W=8*NMB; J0=8*kmax
    # max tau among nonzero valid terms
    tmax=0
    for j in range(0,J0+1):
        hmax=NMB-(j+7)//8
        if hmax<0: continue
        # tau+1=i+j+h, 16 i<=tau
        s=j+hmax
        # largest tau with tau+1-s <= min(n,tau//16)
        t=s-1
        while True:
            t2=s-1+min(n,t//16)
            if t2==t: break
            t=t2
        tmax=max(tmax,t)
    print("row",NMB,kmax,"tmax",tmax)
    ok=True; worst1=None; worst2=None
    for tau in range(2,tau1+1):
        e1=16*(tau+1-tau//16)
        lhs=n**(tau//16)*W**(tau+1)*SP**tau*tau**e1*2**eps
        rhs=CAND**e1
        m=math.log2(rhs)-math.log2(lhs) if lhs<=rhs else -1
        if lhs>rhs: ok=False; print("B1 fail",tau)
        if worst1 is None or m<worst1[0]: worst1=(m,tau)
    F=2**(math.factorial(J0).bit_length()-1)
    for tau in range(tau1+1,tmax+1):
        s=tau+1-tau//16
        em=16*s+112*max(0,s-J0)
        lhs=2**(n+SP+NMB)*W**J0*tau**em*2**eps
        rhs=F*CAND**em
        if lhs>rhs: ok=False; print("B2 fail",tau); continue
        m=math.log2(rhs)-math.log2(lhs)
        if worst2 is None or m<worst2[0]: worst2=(m,tau)
    print(ok,worst1,worst2)
t=time.time()
chk(487,128,300); chk(896,96,300)
print(time.time()-t)
