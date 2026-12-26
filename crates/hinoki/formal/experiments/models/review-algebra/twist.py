# Mixed-basis prefix dependency: find a DEEP-type point z in F with X_{2a}(z) = X_a(alpha_p), a<2, for a domain point alpha_p.
M=(1<<128)-1
def mul(a,b):
    r=0
    while b:
        if b&1: r^=a
        b>>=1; a<<=1
        if a>>128: a^=(1<<128)|0x87
    return r
n1=mul(2,3)            # S_1(x) = x(x+1), x = from_bits(2)
# linear map L(z)=z^2+z over GF(2); solve L(z)=c
cols=[mul(1<<i,1<<i)^(1<<i) for i in range(128)]
def solve(c):
    # gaussian elimination on augmented columns
    basis={}  # pivot bit -> (vec, combo)
    for i,v in enumerate(cols):
        comb=1<<i
        while v:
            h=v.bit_length()-1
            if h in basis: bv,bc=basis[h]; v^=bv; comb^=bc
            else: basis[h]=(v,comb); break
    z=0; v=c
    while v:
        h=v.bit_length()-1
        if h not in basis: return None
        bv,bc=basis[h]; v^=bv; z^=bc
    return z
found=0
for p in range(2,40):
    z=solve(mul(n1,p))
    if z is None: continue
    inv=pow  # check: S1hat(z) = z(z+1)/n1 == p  <=> z(z+1) == n1*p
    assert mul(z,z^1)==mul(n1,p)
    print("alpha_p = position",p,": z =",hex(z),"gives (X_0,X_2)(z) = (X_0,X_1)(alpha_p)"); found+=1
    if found==3: break
print("solvable for", sum(solve(mul(n1,p)) is not None for p in range(2,514)),"of 512 positions p in [2,514)")
