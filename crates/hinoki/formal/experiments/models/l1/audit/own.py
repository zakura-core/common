# audit: independent arithmetic of level1.md sections 7, 9 (own code, exact rationals)
from fractions import Fraction as Fr
from math import comb, log2
from functools import lru_cache
L=lambda x: log2(float(x))
def hyp(N,K,n,j): return Fr(comb(K,j)*comb(N-K,n-j),comb(N,n))
def hge(N,K,n,j): return sum(hyp(N,K,n,i) for i in range(j,min(K,n)+1))
p=[None]+[Fr(x)*(1+Fr(1,2**38)) for x in (2.7597e-5,3.8058e-10,3.4971e-15,2.4088e-20,1.3267e-25,6.0855e-31,2.3915e-36)]
nm=lambda j: sum(hyp(2**16,s,28,s-1)*hge(2**17,8*s,37,j) for s in (1,1,2,4,8))
print("nmax",[round(L(nm(j)),2) for j in range(1,8)])
first=p[7]+sum(nm(j)*p[7-j] for j in range(1,7))
print("first",L(first))
EL1=hge(2**16,16,28,11); L0=hge(2**17,128,37,13); print("EL1",L(EL1),"L0",L(L0))
# occupancy profile distribution by DP over octets is infeasible directly (2^14 octets); use generating function:
# number of ways: choose for each octet a count 0..8 with weight C(8,c); track (sorted profile) -> use partitions
def parts(rem,mx):
    if rem==0: yield (); return
    for a in range(min(rem,mx),0,-1):
        for r in parts(rem-a,a): yield (a,)+r
Moct=2**14; den=comb(8*Moct,37); tot=0
from collections import Counter
PN={};PNp={};PL={}
cnt=0
for pr in parts(37,8):
    cnt+=1
    w=1; left=Moct
    for size,c in sorted(Counter(pr).items()):
        w*=comb(left,c)*comb(8,size)**c; left-=c
    q=Fr(w,den); tot+=q; m=len(pr)
    # P[at least 2 of m uniform octets among 32 low] 
    lowlt2=Fr(comb(Moct-32,m)+32*comb(Moct-32,m-1),comb(Moct,m))
    for mm in range(2,9):
        if sum(pr[:mm])>=8: PN[mm]=PN.get(mm,0)+q; PL[mm]=PL.get(mm,0)+q*(1-lowlt2)
        if sum(pr[1:mm+1])>=8: PNp[mm]=PNp.get(mm,0)+q
assert tot==1; print("profiles",cnt)
qq=Fr(41,2**16-27)
A=lambda rho: PNp.get(rho+2,0)+PL.get(rho+2,0)
terms=[comb(28,r)*qq**r*A(r) for r in range(6)]; tail=comb(28,6)*qq**6
print("terms",[round(L(t),2) for t in terms],"tail",round(L(tail),2))
EGP=L0+sum(terms)+tail; print("EGP",L(EGP))
ch=Fr(1,1)*(2.0**-90.6+2.0**-94.0+2.0**-103.1+2.0**-113.7+2.0**-115.2+2.0**-121+2.0**-124+2.0**-99.4)
second=p[1]*(EGP+EL1)
print("second",L(second),"chall",L(ch),"total",float(first+second+ch),L(first+second+ch))
print("no H-pos:",float(p[1]+ch),L(p[1]+ch))
print("r=0 proved (hyp):",L(first+p[1]*(L0+terms[0]+EL1)+ch))
print("dead word",(658/2032)**16,(985/2032)**16,1888*(658/2032)**16)
print("E_e1",L(Fr(comb(37,7)*3,2**128)),"Bx",L(Fr(255765*2**16,2**128)),"E'D",L(Fr(19216,2**128-1)),"A",L(Fr(7140,2**128)))
