# own GF(2^128) arithmetic (x^128 = x^7+x^2+x+1) and novel basis, written from commitment.rs NovelBasis
M128=(1<<128)-1
def mul(a,b):
    r=0
    while b:
        if b&1: r^=a
        b>>=1; a<<=1
    # reduce
    for i in range(r.bit_length()-1,127,-1):
        if (r>>i)&1: r^=(1<<i)^(0x87<<(i-128))
    return r
def inv(a):
    r=1; s=a
    for i in range(1,128):
        s=mul(s,s); r=mul(r,s)
    return r
ML=18
nrm=[]; nin=[]
for i in range(ML):
    v=1<<i
    for j in range(i): v=mul(v,v^nrm[j])
    nrm.append(v); nin.append(inv(v))
def bat(log,pt):
    o=[1]; v=pt
    for i in range(log):
        n=mul(v,nin[i]); o=o+[mul(x,n) for x in o]; v=mul(v,v^nrm[i])
    return o
def solve(A,b):
    # solve A x = b (square, list of rows); returns x or None
    n=len(A); M=[row[:]+[bb] for row,bb in zip(A,b)]
    for c in range(n):
        p=next((r for r in range(c,n) if M[r][c]),None)
        if p is None: return None
        M[c],M[p]=M[p],M[c]; iv=inv(M[c][c]); M[c]=[mul(iv,x) for x in M[c]]
        for r in range(n):
            if r!=c and M[r][c]:
                f=M[r][c]; M[r]=[x^mul(f,y) for x,y in zip(M[r],M[c])]
    return [M[r][n] for r in range(n)]
def rank(A):
    A=[r[:] for r in A]; rk=0; ncol=len(A[0]) if A else 0
    for c in range(ncol):
        p=next((r for r in range(rk,len(A)) if A[r][c]),None)
        if p is None: continue
        A[rk],A[p]=A[p],A[rk]; iv=inv(A[rk][c]); A[rk]=[mul(iv,x) for x in A[rk]]
        for r in range(len(A)):
            if r!=rk and A[r][c]:
                f=A[r][c]; A[r]=[x^mul(f,y) for x,y in zip(A[r],A[rk])]
        rk+=1
    return rk
