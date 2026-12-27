# Polynomial identities by evaluation (degree <= 3 identities; 2000 random points in F_p, and
# exhaustive over GF(2^4)^5 for the characteristic-2 ones).
import random, itertools
p=0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001
random.seed(1)
for _ in range(2000):
    a,b,a2,b2,tau,L,R=[random.randrange(p) for _ in range(7)]
    X=(L+a)%p; Y=(R+b)%p
    assert (X*Y - Y*a - X*b + a*b - L*R)%p==0
    d=(a-tau*a2)%p; e=(b-b2)%p
    assert (d*e - a*b + tau*a2*b2 + tau*e*a2 + d*b2)%p==0
print("Pallas masked product and sacrifice identities: OK on 2000 random points of F_p (degree <= 3)")
def mul(a,b,n=4,poly=0x13):
    r=0
    while b:
        if b&1: r^=a
        a<<=1
        if a>>n: a^=poly
        b>>=1
    return r
cnt=0
for a,b,a2,b2,tau in itertools.product(range(16),repeat=5):
    d=a^mul(tau,a2); e=b^b2
    assert mul(d,e)^mul(a,b)^mul(tau,mul(a2,b2))^mul(tau,mul(e,a2))^mul(d,b2)==0
    cnt+=1
for a,b,l,r in itertools.product(range(16),repeat=4):
    assert mul(l^a,r^b)^mul(r^b,a)^mul(l^a,b)^mul(a,b)^mul(l,r)==0
print(f"GKR sacrifice identity exhaustive over GF(16)^5 ({cnt} points) and product identity over GF(16)^4: OK")
