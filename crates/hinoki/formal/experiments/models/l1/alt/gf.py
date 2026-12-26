# GF(2^128) mod x^128+x^7+x^2+x+1, novel basis constants (as commitment.rs NovelBasis)
MASK=(1<<128)-1
def clmul(a,b):
    r=0
    while b:
        if b&1: r^=a
        a<<=1; b>>=1
    return r
def red(r):
    for i in range(r.bit_length()-1,127,-1):
        if (r>>i)&1: r^=(0x87|(1<<128))<<(i-128)
    return r
def mul(a,b): return red(clmul(a,b))
def inv(a):
    r=1; s=a
    for i in range(1,128):
        s=mul(s,s); r=mul(r,s)
    return r
LOG=17
norm=[]; ninv=[]
for i in range(LOG):
    v=1<<i
    for n in norm: v=mul(v,v^n)
    norm.append(v); ninv.append(inv(v))
def S(i,p):
    """normalized subspace polynomial S_i at field element p"""
    for n in norm[:i]: p=mul(p,p^n)
    return mul(p,ninv[i])
# W[b][c] = S_b(x^c)
W=[[S(b,1<<c) for c in range(LOG)] for b in range(11)]
def Wv(b,y):
    r=0; c=0
    while y:
        if y&1: r^=W[b][c]
        y>>=1; c+=1
    return r
