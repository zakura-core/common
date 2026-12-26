# GC2 check: the 16 vectors a(p), p in [16,32) (octets 2,3) in B=F^8 are in general position
# (every 8 of them independent) <=> all minors of the 8x8 transition matrix M[i][i'] with
# a(24+i) = sum_i' M[i][i'] a(16+i') are nonzero.  M[i][i'] = prod_{b<3} (1 + W_b(24+i) + W_b(16+i')).
from gf import *
from itertools import combinations
def det(M):
    M=[r[:] for r in M]; n=len(M); d=1
    for c in range(n):
        p=next((r for r in range(c,n) if M[r][c]),None)
        if p is None: return 0
        M[c],M[p]=M[p],M[c]; d=mul(d,M[c][c]); iv=inv(M[c][c])
        for r in range(c+1,n):
            if M[r][c]:
                f=mul(M[r][c],iv)
                for k in range(c,n): M[r][k]^=mul(f,M[c][k])
    return d
def ML(pt):
    v=[1]
    for x in pt: v=v+[mul(t,x) for t in v]
    return v
def a(p): return ML([Wv(b,p) for b in range(3)])
for (P,Pq) in [(2,3),(4,5),(4,7),(1000,1001)]:
    M=[[1]*8 for _ in range(8)]
    for i in range(8):
        for j in range(8):
            t=1
            for b in range(3): t=mul(t,1^Wv(b,8*Pq+i)^Wv(b,8*P+j))
            M[i][j]=t
    # verify transition formula on one row
    A=[a(8*P+j) for j in range(8)]; tgt=a(8*Pq+3); acc=[0]*8
    for j in range(8):
        for k in range(8): acc[k]^=mul(M[3][j],A[j][k])
    assert acc==tgt
    n=0; z=0
    for k in range(1,9):
        for R in combinations(range(8),k):
            for C in combinations(range(8),k):
                n+=1
                if det([[M[r][c] for c in C] for r in R])==0: z+=1
    print("octets %d,%d: transition formula ok; minors %d, vanishing %d"%(P,Pq,n,z))
