from math import comb, log2
import sys
from fractions import Fraction as Fr
RES,ALL,SPc,NMB=985,2032,1056,236
t=14
tot=0;rows=[]
for i in range(0,3):
  for h in range(0,3):
    for j in range(0,60):
        T=i+j+h-t
        if T<16*i or T<0: continue
        E=16*j+128*h; e0=max(0,2*T-16*i)
        if e0>E: continue
        cnt=comb(66,i)*comb(1888,j)*comb(236-(j+7)//8,h)*comb(SPc-16*i,T-16*i)
        A=((RES+T)/ALL)**E
        D=ALL-min(j+h,NMB)+1
        B=float(sum(Fr(comb(E,e)*T**e*RES**(E-e),D**E) for e in range(e0,min(E,e0+40)+1)))
        v=cnt*min(1,A,B); tot+=v; rows.append((v,i,j,h,T,A<B))
rows.sort(reverse=True)
print(log2(tot))
for r in rows[:12]: print(log2(r[0]),r[1:])
