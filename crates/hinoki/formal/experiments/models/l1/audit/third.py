# audit: third code line (own Python field + novel basis written from commitment.rs l.266-304, binary_field.rs l.245-250)
# checks: (F4) sample, aliases, EXH-K, Theta_c (c<=5) by solving, nonzero entries, Theta_5 2x2 minors, N MDS (1820 minors), section-4 relation
import itertools, random, sys
R=0x87
def mul(a,b):
    r=0
    while b:
        if b&1: r^=a
        b>>=1; a<<=1
    # reduce (r < 2^255)
    for _ in range(2):
        hi=r>>128; r&=(1<<128)-1
        t=0; s=hi; k=0
        while s:
            if s&1: t^=R<<k
            s>>=1; k+=1
        r^=t
    return r
def inv(a):
    r=1; s=mul(a,a)
    for _ in range(127): r=mul(r,s); s=mul(s,s)
    return r
assert mul(1<<127,2)==0x87 and mul(inv(12345),12345)==1
NRM=[];
for i in range(17):
    v=1<<i
    for n in NRM: v=mul(v,v^n)
    NRM.append(v)
INV=[inv(v) for v in NRM]
def W(pt,nb):
    out=[]; v=pt
    for i in range(nb): out.append(mul(v,INV[i])); v=mul(v,v^NRM[i])
    return out
def at(log,pt,off=0):          # basis.at with W_{off+i}
    w=W(pt,log+off); o=[1]
    for i in range(log):
        o+= [mul(x,w[off+i]) for x in o]
    return o
c=lambda y: at(8,y)
b=lambda P: at(8,8*P,3)
# b(P)_k must equal X_{8k}(8P): compare with the 2^11 basis at point 8P, indices 8k
for P in (0,1,5,77,9000):
    full=at(11,8*P); assert b(P)==[full[8*k] for k in range(256)]
    p=8*P+3; fp=at(11,p); a=at(3,p); assert all(fp[8*k+l]==mul(a[l],b(P)[k]) for k in range(0,256,17) for l in range(8))
print("tensor form of level-0 rows ok")
random.seed(5)
for _ in range(300):
    y=random.randrange(1<<17); w=W(y,11)
    for bb in range(11):
        assert (w[bb]==0)==((y>>bb)==0) and (w[bb]==1)==((y>>bb)==1) and w[bb]==W((y>>bb)<<bb,11)[bb]
print("(F4) on 300 random points ok")
assert c(0)==b(0) and c(1)==b(1); print("aliases ok")
# EXH-K: F2-rank of basis images
rows=[]
for i in range(16): w=W(1<<i,8); rows.append((w[5]|(w[6]<<128)|(w[7]<<256),1<<i))
for i in range(14): w=W(8<<i,11); rows.append((w[8]|(w[9]<<128)|(w[10]<<256),1<<(16+i)))
basis={}; ker=[]
for v,cmb in rows:
    while v:
        h=v.bit_length()-1
        if h in basis: bv,bc=basis[h]; v^=bv; cmb^=bc
        else: basis[h]=(v,cmb); break
    if v==0: ker.append(cmb)
print("EXH-K rank",len(basis),"kernel dim",len(ker))
span=set([0])
for k in ker: span|={s^k for s in span}
ok=all(((s&0xffff)>>5)==((s>>16)>>5) and ((s&0xffff)>>5) in (0,1) for s in span)
want=sum(1 for y5 in (0,1))*32*32
print("kernel = {y>>5 = P>>5 in {0,1}}:",ok and len(span)==2*32*32)
# linear solve helper
def solve(A,rhs):   # A: n x n (list of rows), returns x with x A = rhs  (rows of A are basis vectors)
    n=len(A); M=[list(A[j][i] for j in range(n))+[rhs[i]] for i in range(n)]
    for col in range(n):
        p=next(i for i in range(col,n) if M[i][col]); M[col],M[p]=M[p],M[col]
        iv=inv(M[col][col]); M[col]=[mul(x,iv) for x in M[col]]
        for i in range(n):
            if i!=col and M[i][col]:
                f=M[i][col]; M[i]=[x^mul(f,z) for x,z in zip(M[i],M[col])]
    return [M[i][n] for i in range(n)]
Theta={}
for cc in range(1,6):
    lo=1<<cc; n=lo
    cy=[c(y) for y in range(lo,2*lo)]
    A=[v[lo:2*lo] for v in cy]            # coordinates [lo,2lo)
    T=[]; bad=0; zero=0
    for P in range(lo,2*lo):
        bp=b(P); th=solve(A,bp[lo:2*lo]); T.append(th); zero+=th.count(0)
        chk=[0]*256
        for t,v in zip(th,cy):
            if t: chk=[x^mul(t,z) for x,z in zip(chk,v)]
        if chk!=bp: bad+=1
    Theta[cc]=T; print("Theta_%d: b(P)=sum Theta c(y) on 256 coords, violations %d, zero entries %d"%(cc,bad,zero))
    sys.stdout.flush()
T5=Theta[5]; cnt=z=0
for a_,b_ in itertools.combinations(range(32),2):
    ra,rb=T5[a_],T5[b_]
    pr1=[[mul(ra[i],rb[j]) for j in range(32)] for i in range(32)]
    for i in range(32):
        for j in range(i+1,32):
            cnt+=1
            if pr1[i][j]==pr1[j][i]: z+=1
print("Theta_5 2x2 minors",cnt,"vanishing",z); sys.stdout.flush()
# relation space N on [0,32): combos of c(y), y<32, supported on coordinates [16,20)
C=[c(y)[:32] for y in range(32)]
G=[]
for i in range(4):
    e=[0]*32; e[16+i]=1; d=solve(C,e); G.append(d)
    full=[0]*256
    for y in range(32):
        if d[y]: full=[x^mul(d[y],zv) for x,zv in zip(full,c(y))]
    assert all(full[k]==(1 if k==16+i else 0) for k in range(256))
def det(M):
    n=len(M); M=[r[:] for r in M]; d=1
    for col in range(n):
        p=next((i for i in range(col,n) if M[i][col]),None)
        if p is None: return 0
        M[col],M[p]=M[p],M[col]; d=mul(d,M[col][col]); iv=inv(M[col][col])
        for i in range(col+1,n):
            if M[i][col]:
                f=mul(M[i][col],iv); M[i]=[x^mul(f,zv) for x,zv in zip(M[i],M[col])]
    return d
cnt=z=0
for cols in itertools.combinations(range(16,32),4):
    cnt+=1
    if det([[G[i][y] for y in cols] for i in range(4)])==0: z+=1
print("EXH-N: 4x4 minors of N on [16,32):",cnt,"vanishing",z)
# low part of N: weights of the generators on [0,16) (not used, information)
# section 4: b(2), b(3) in span(c(2), c(3)) on all coordinates
T1=Theta[1]; print("b(2),b(3) in span(c(2),c(3)): Theta_1 =",[[hex(x)[:10] for x in r] for r in T1], "det!=0:", det(T1)!=0)
