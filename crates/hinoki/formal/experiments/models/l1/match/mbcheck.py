# mbcheck.py -- independent recomputation (exact rationals) of the leading terms of the union bound, old and new reserve.
from fractions import Fraction as Fr
from math import comb, log2
def term(i,j,h,t,RES,SP,NP,NW=1888,NB=236,ALLOWED=2032):
    T=i+j+h-t; E=16*j+128*h
    if T<16*i or T<0 or T>SP: return Fr(0)
    emin=max(0,2*T-16*i)
    if emin>E: return Fr(0)
    cnt=comb(NP,i)*comb(NW,j)*comb(NB,h)*comb(SP-16*i,T-16*i)
    A=min(Fr(1),Fr(RES+T,ALLOWED))**E
    D=ALLOWED-min(j+h,236)+1
    B=sum(comb(E,e)*Fr(T,D)**e*Fr(RES,D)**(E-e) for e in range(emin,E+1))
    return cnt*min(A,B,Fr(1))
for name,RES,SP,NP in [("old",985,1056,66),("new",658,1386,77)]:
    for t in (1,2,3):
        tot=Fr(0); rows=[]
        for i in range(0,2):
            for j in range(0,t+4):
                for h in range(0,3):
                    if i+j+h<t: continue
                    x=term(i,j,h,t,RES,SP,NP)
                    if x>0: tot+=x; rows.append((float(x),i,j,h))
        rows.sort(reverse=True)
        print(name,"t=%d"%t,"partial sum over i<=1, j<=t+3, h<=2: %.6e (2^%.3f)"%(float(tot),log2(tot)),"top:",["%.3e@%s"%(r[0],r[1:]) for r in rows[:4]])
