# Independent exact check of Lemma C / Lemma KP objects: rho_xy = rank((R_x+R_y)G) over GF(2^128), x^128+x^7+x^2+x+1
# own field code; stand-in geometry (N=2^15 words, 16 lanes, 2048 pads, first_block 2560, final lanes 128)
import random, sys
M=(1<<128)-1
def mul(a,b):
    r=0
    while b:
        if b&1: r^=a
        b>>=1; a<<=1
    # reduce 255-bit
    for _ in range(2):
        hi=r>>128; r&=M
        r^= hi ^ (hi<<1) ^ (hi<<2) ^ (hi<<7)
    return r
def inv(a):
    r=1; e=(1<<128)-2; b=a
    while e:
        if e&1: r=mul(r,b)
        b=mul(b,b); e>>=1
    return r
LOG=11
norm=[]
for i in range(LOG):
    v=1<<i
    for n in norm: v=mul(v,v^n)
    norm.append(v)
invs=[inv(n) for n in norm]
def at(point):
    out=[1]; v=point
    for i in range(LOG):
        nz=mul(v,invs[i])
        out+= [mul(o,nz) for o in out]
        v=mul(v,v^norm[i])
    return out
assert norm[0]==1
rng=random.Random(20261227)
for x in [0,1,5,77777,131071, rng.randrange(1<<17)]:
    w=at(x); assert w[0]==1 and w[1]==x, x
print("X_0=1, X_1(alpha_x)=from_bits(x): ok on samples")
WORDS=1<<15; PADS=2048; FB=2560; FL=128
def mixer(seed):
    r=random.Random(seed); out=[]
    for lane in range(FL):
        avail=[i for i in range(PADS) if i%FL!=lane]
        for i,pos in enumerate(range(FB+lane,WORDS,FL)):
            j=i+r.randrange(len(avail)-i); avail[i],avail[j]=avail[j],avail[i]
            s=0
            while s==0: s=r.getrandbits(128)
            out.append((pos,avail[i],s))
    return out
def rank(rows):
    rows=[r[:] for r in rows]; rk=0; ncol=len(rows[0])
    for c in range(ncol):
        p=None
        for i in range(rk,len(rows)):
            if rows[i][c]: p=i;break
        if p is None: continue
        rows[rk],rows[p]=rows[p],rows[rk]
        iv=inv(rows[rk][c])
        for i in range(rk+1,len(rows)):
            if rows[i][c]:
                f=mul(rows[i][c],iv)
                rows[i]=[a^mul(f,b) if b else a for a,b in zip(rows[i],rows[rk])]
        rk+=1
        if rk==len(rows): break
    return rk
mx=mixer(1)
def diffrank(x,y,mx,zero_scales=False):
    wx,wy=at(x),at(y); u=[a^b for a,b in zip(wx,wy)]
    rows=[[0]*PADS for _ in range(16)]
    for p in range(PADS): rows[p%16][p]^=u[p>>4]
    if not zero_scales:
        for pos,pad,s in mx:
            if u[pos>>4]: rows[pos%16][pad]^=mul(s,u[pos>>4])
    nz=sum(1 for a in u if a)
    return rank(rows),nz
pairs=[(0,1),(2,3),(6,7),(100,101),(8,131071),(rng.randrange(1<<17),rng.randrange(1<<17))]
for x,y in pairs:
    r,nz=diffrank(x,y,mx); print("pair",x,y,"nonzero words of ev_x+ev_y:",nz,"rho_xy =",r); sys.stdout.flush()
# adversarial scales: Lemma KP is a probability statement; show rho can be < 16 for chosen scales (pair (0,1): u = e_1)
# for (0,1) only word 1 is nonzero, word 1 < 128 is a pad word -> rho = 16 for ALL scales
