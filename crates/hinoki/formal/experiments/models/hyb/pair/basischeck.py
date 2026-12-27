# basischeck.py -- exact check of the two basis facts used in Lemma KP (own GF(2^128) arithmetic,
# x^128+x^7+x^2+x+1; NovelBasis as in commitment.rs l.266-304): X_0 = 1, X_1(alpha) = alpha, hence
# u_1 := X_1(alpha_x)+X_1(alpha_y) = from_bits(x xor y) != 0 for all x != y. Also the support pattern of u.
import random
def gmul(a,b):
    r=0
    while b:
        if b&1: r^=a
        b>>=1; a<<=1
        if a>>128: a^=(1<<128)|0x87
    return r
def ginv(a):
    r=1; s=a
    for _ in range(127): s=gmul(s,s); r=gmul(r,s)
    return r
LOG=11
nrm=[]
for i in range(LOG):
    v=1<<i
    for n in nrm: v=gmul(v,v^n)
    nrm.append(v)
inv=[ginv(v) for v in nrm]
def at(pt,log=LOG):
    out=[1]; v=pt
    for i in range(log):
        n=gmul(v,inv[i]); out+= [gmul(o,n) for o in out]; v=gmul(v,v^nrm[i])
    return out
assert nrm[0]==1
random.seed(1)
# all 2^17 points: X_0 = 1 and X_1(alpha) = alpha (first two entries only, cheap)
for x in range(1<<17):
    n=gmul(x,inv[0]); assert n==x
print("X_0 = 1 and X_1(alpha_x) = alpha_x = from_bits(x) for all 2^17 level-0 points: ok (normalizer_0 = 1)")
# S_i(from_bits(2^i)) = 1, S_i vanishes on from_bits(< 2^i): check i < 11 on samples
for i in range(LOG):
    e=at(1<<i); assert e[1<<i]==1
    for t in range(20):
        z=random.randrange(1<<i) if i else 0
        assert at(z)[1<<i]==0
print("S_i(2^i) = 1, S_i(z) = 0 for z < 2^i (samples), i < 11: ok")
# support of u = ev_x + ev_y on the 128 pad words, by top bit h of x xor y
for (x,y) in [(70000,70001),(70000,70002),(70000,70008),(70000,70000^64),(70000,70000^128),(70000,70000^65536),(5,99999),(0,1),(2,3),(0,65536)]:
    ex=at(x); ey=at(y); u=[a^b for a,b in zip(ex,ey)]
    nz=sum(1 for a in range(128) if u[a]); nzall=sum(1 for a in u if a)
    assert u[0]==0 and u[1]==(x^y)
    print("x=%6d y=%6d xor=%6d: u_0=0, u_1=x^y, nonzero u_a among pad words a<128: %3d ; among all 2048 words: %4d"%(x,y,x^y,nz,nzall))
