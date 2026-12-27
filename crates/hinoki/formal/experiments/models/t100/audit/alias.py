# own GF(2^128) (x^128+x^7+x^2+x+1); check aliases c(0)=b(0), c(1)=b(1), and b=1 on classes 2,3 (the 4 coplanar class vectors)
M=(1<<128)-1
def mul(a,b):
    r=0
    while b:
        if b&1: r^=a
        b>>=1; a<<=1
        if a>>128: a=(a&M)^0x87
    return r
def inv(a):
    r=1; s=a
    for _ in range(127): s=mul(s,s); r=mul(r,s)
    return r
nrm=[]; 
for i in range(18):
    v=1<<i
    for j in range(i): v=mul(v,v^nrm[j])
    nrm.append(v)
nin=[inv(v) for v in nrm]
def W(b,y):   # normalised subspace polynomial of V_b at y
    v=y
    for i in range(b): v=mul(v,v^nrm[i])
    return mul(v,nin[b])
def X(n,y):
    r=1; b=0
    while n>>b:
        if (n>>b)&1: r=mul(r,W(b,y))
        b+=1
    return r
for P in (0,1):
    assert all(X(k,P)==X(8*k,8*P) for k in range(256)), P
print("aliases c(0)=b(0), c(1)=b(1) on all 256 coordinates: ok")
import random
random.seed(5)
for N in (16,17,18):   # W_b values do not depend on the tree size: basis is the same; nothing to vary
    pass
ok=all(W(7,y)==1 for y in range(128,256)) and all(W(10,8*P)==1 for P in range(128,256))
print("W_7=1 on rows [128,256), W_10(8P)=1 on octets [128,256):", ok)
vals=set()
for y in (128,192): vals.add(("r",W(6,y)))
for P in (128,192): vals.add(("o",W(9,8*P)))
print("distinct a-values on the four classes:", len({v for _,v in vals}))
