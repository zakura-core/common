# Exact checks of the identities used in cv-layers.md.
import random, itertools
try:
    import sympy as sp
    a,b,a2,b2,tau,L,R,x,y=sp.symbols('a b a2 b2 tau L R x y')
    # Pallas masked product: x=L+a, y=R+b, value = x*y - y*a - x*b + a*b == L*R
    X=L+a; Y=R+b
    assert sp.expand(X*Y - Y*a - X*b + a*b - L*R)==0
    # Pallas sacrifice: d=a-tau*a2, e=b-b2 ; d*e - c + tau*c2 + tau*e*a2 + d*b2 == 0 with c=ab,c2=a2*b2
    d=a-tau*a2; e=b-b2
    assert sp.expand(d*e - a*b + tau*a2*b2 + tau*e*a2 + d*b2)==0
    # GKR (char 2): d=a+tau*a2, e=b+b2 ; d*e + c + tau*c2 + tau*e*a2 + d*b2 == 0 mod 2
    d=a+tau*a2; e=b+b2
    p=sp.Poly(sp.expand(d*e + a*b + tau*a2*b2 + tau*e*a2 + d*b2), a,b,a2,b2,tau, modulus=2)
    assert p.is_zero
    # GKR product check: (l+a)(r+b) + (r+b)a + (l+a)b + ab == l r  (char 2)
    l,r=sp.symbols('l r')
    p=sp.Poly(sp.expand((l+a)*(r+b) + (r+b)*a + (l+a)*b + a*b + l*r), a,b,l,r, modulus=2)
    assert p.is_zero
    print("sympy identities: OK (Pallas product, Pallas sacrifice, GKR sacrifice, GKR product)")
except ImportError:
    print("sympy missing; identities not checked symbolically")
# XOR linearisation: s = m ^ p  ==>  s = m + sum_j p_j (1-2 m_j) 2^j, exhaustive on 8 bits
for m in range(256):
    for p in range(256):
        s=m^p
        assert s == m + sum(((p>>j)&1)*(1-2*((m>>j)&1))*(1<<j) for j in range(8))
print("XOR linearisation exhaustive on 8-bit pairs: OK")
# x -> x^2+x on GF(2^8) (poly 0x11b) and GF(2^16) (0x1100b): image == trace-zero elements, 2-to-1
def mk(n,poly):
    def mul(a,b):
        r=0
        while b:
            if b&1: r^=a
            a<<=1
            if a>>n: a^=poly
            b>>=1
        return r
    return mul
for n,poly in ((8,0x11b),(16,0x1100b)):
    mul=mk(n,poly)
    def tr(x):
        s=x;p=x
        for _ in range(n-1):
            p=mul(p,p); s^=p
        return s
    img={}
    for x in range(1<<n):
        v=mul(x,x)^x
        img[v]=img.get(v,0)+1
    t0={x for x in range(1<<n) if tr(x)==0}
    assert set(img)==t0 and all(c==2 for c in img.values()) and len(t0)==1<<(n-1)
    print(f"GF(2^{n}): image of x^2+x == trace-zero hyperplane, every fibre of size 2: OK (exhaustive)")
# statistical distance of (uniform 512-bit) mod p from uniform on Z_p, exact
p=0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001
N=1<<512
q,r=divmod(N,p)
# r residues have probability (q+1)/N, p-r have q/N
from fractions import Fraction
sd=Fraction(r*( (q+1)*p - N ),N*p)   # sum over the r heavy residues of ((q+1)/N - 1/p)
import math
print("Pallas p bits:", p.bit_length(), " SD(from_uniform_bytes, uniform) = 2^%.3f" % (math.log2(sd)))
