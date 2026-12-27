# reviewer's own GF(2^128) = F_2[x]/(x^128+x^7+x^2+x+1), novel basis as in commitment.rs NovelBasis::new / at
import random, sys
MOD=(1<<128)|0x87
def mul(a,b):
    r=0
    while b:
        if b&1: r^=a
        b>>=1; a<<=1
        if a>>128: a^=MOD
    return r
def inv(a):
    # a^(2^128-2)
    r=1; e=(1<<128)-2; b=a
    while e:
        if e&1: r=mul(r,b)
        b=mul(b,b); e>>=1
    return r
assert mul(1<<127,2)==0x87
LOG=19
norm=[]
for i in range(LOG):
    v=1<<i
    for n in norm: v=mul(v,v^n)
    norm.append(v)
invn=[inv(v) for v in norm]
def S(b,pt):
    for n in norm[:b]: pt=mul(pt,pt^n)
    return mul(pt,invn[b])
# S_b on the F_2-basis x^i : linear map; table Sx[b][i]
Sx=[[S(b,1<<i) for i in range(LOG)] for b in range(LOG)]
ok=all(Sx[b][i]==0 for b in range(LOG) for i in range(b)) and all(Sx[b][b]==1 for b in range(LOG))
print("S_b(x^i)=0 for i<b and S_b(x^b)=1, b<19:", ok)
# linearity spot check
random.seed(1)
bad=0
for _ in range(300):
    b=random.randrange(LOG); u=random.getrandbits(19); v=random.getrandbits(19)
    if S(b,u)^S(b,v)!=S(b,u^v): bad+=1
print("additivity violations (300 random):", bad)
def Sb(b,q):  # via linearity
    r=0; i=0
    while q:
        if q&1: r^=Sx[b][i]
        q>>=1; i+=1
    return r
# consequence: S_b(from_bits(q))=0 iff q<2^b ; =1 for 2^b<=q<2^(b+1) -- exhaustive q<2^13 here
viol=0
for b in range(13):
    for q in range(1<<13):
        v=Sb(b,q)
        if (v==0)!=(q<(1<<b)): viol+=1
        if (1<<b)<=q<(2<<b) and v!=1: viol+=1
print("zero/one pattern violations, q<2^13, b<13:", viol)
print("constants (rs-special sec 7): S_3 at classes 2,3:", hex(Sb(3,16)),hex(Sb(3,24)), " S_3 classes 4..7:", [hex(Sb(3,8*c)) for c in range(4,8)], " S_4:", [hex(Sb(4,8*c)) for c in range(4,8)])
# rs-cross section 4: C_w := {(q,c): S_b(beta_q)=S_{b+3}(alpha_{8c}) for all b in [w,nb)} has dim exactly 2w+1
def rank_f2(rows):
    piv={}
    r=0
    for v in rows:
        while v:
            h=v.bit_length()-1
            if h in piv: v^=piv[h]
            else: piv[h]=v; r+=1; break
    return r
for name,L1,LC,nb in [("2^16",17,15,9),("2^17",18,16,10),("2^13",13,10,6)]:
    res=[]
    for w in range(nb+1):
        # unknowns: L1 bits of q, LC bits of c. For each b in [w,nb): sum_i q_i S_b(x^i) + sum_j c_j S_{b+3}(x^{j+3}) = 0 (128 F_2-equations)
        # column vectors: for each unknown, concatenation over b of the 128-bit value
        cols=[]
        for i in range(L1):
            v=0
            for t,b in enumerate(range(w,nb)): v|=Sx[b][i]<<(128*t)
            cols.append(v)
        for j in range(LC):
            v=0
            for t,b in enumerate(range(w,nb)): v|=Sx[b+3][j+3]<<(128*t)
            cols.append(v)
        rk=rank_f2(cols)   # rank of the map (q,c) -> values ; kernel dim = L1+LC-rk
        res.append((w,L1+LC-rk))
    print(name,"kernel dims (w,dim):",res," expected dim 2w+1 for w<nb:", all(d==2*w+1 for w,d in res if w<nb))
# shell fact used by NEG and my extension: X_{32+j}(beta_q)=X_j(beta_q) for q in [32,64)
print("S_5=1 on [32,64):", all(Sb(5,q)==1 for q in range(32,64)), " S_4=1 on [16,32):", all(Sb(4,q)==1 for q in range(16,32)))
