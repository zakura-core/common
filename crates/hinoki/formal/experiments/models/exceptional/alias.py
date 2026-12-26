from gf import *
# sanity: triangular structure
for b in range(11):
    for c in range(LOG):
        if c<b: assert W[b][c]==0
        if c==b: assert W[b][c]==1
# alias kernel at level j: {(y,P) in F2^16 x F2^14 : W_b(y) = W_{b+3}(8P) for all j<=b<8}
def f2rank_kernel(vecs):
    # vecs: list of ints (F2 vectors); return kernel basis as bitmasks over index
    basis=[]  # (vec, combo)
    ker=[]
    for i,v in enumerate(vecs):
        combo=1<<i
        for bv,bc in basis:
            if v ^ bv < v: v^=bv; combo^=bc
        if v: basis.append((v,combo)); basis.sort(reverse=True)
        else: ker.append(combo)
    return ker
for j in range(8):
    gens=[]
    for c in range(16):   # y bit c
        v=0
        for b in range(j,8): v=(v<<128)|W[b][c]
        gens.append(v)
    for c in range(14):   # P bit c -> position bit c+3
        v=0
        for b in range(j,8): v=(v<<128)|W[b+3][c+3]
        gens.append(v)
    ker=f2rank_kernel(gens)
    desc=[]
    for k in ker:
        y=k&0xffff; P=k>>16
        desc.append((y,P))
    # structural kernel: y<2^j, P<2^j free, plus (2^j,2^j)
    struct=2*j+1
    print("level j=%d: alias kernel F2-dim=%d (structural %d); generators (y,P):"%(j,len(ker),struct), [d for d in desc if not (d[0]<(1<<j) and d[1]==0) and not (d[0]==0 and d[1]<(1<<j))])
# Delta_c = W_{c-1}(2^c) + W_{c+2}(2^{c+3})
for c in range(1,8):
    d=W[c-1][c]^W[c+2][c+3]
    print("Delta_%d in F2: %s"%(c, d in (0,1)))
# does the level-0 flag coincide with the level-1 flag anywhere beyond V_1?  compare X'_2 normalisation etc.
print("W_0(2)=x:",W[0][1]==2, " W_3(16)=",hex(W[3][4]))
