#!/usr/bin/env python3
"""matchdef.py dump.bin [nrand]: matching statistics of the mixer of a real transcript (r3k-run).

Reads only the public header of a HNKX4 dump (geometry, mixer list, query counts). Objects of
hyb-scope.md 4.3 / row-condition.md section 6:
  nu  = h + f0+f1+f2+f3 + q0 slice vectors, reserve = pads [0, 16(nu+1)),
  del = (h+f0+..+f3) + 2 + (f4+f5+f6) + q0 + q1, K' = first del blocks of K_U = pad blocks + mixed blocks,
  K_mix = the mixed blocks of K' (all mixed blocks if there are fewer than del - P/128: flagged NO-K').
Graph M(pi, K1): left = pad words outside the reserve (own 16 pads), every 16-position word of the K_mix
blocks (its pads outside the reserve), one vertex per other mixed block (its 128 pads outside the reserve);
right = pads outside the reserve. Deficiency = |left| - maximum matching (exact, augmenting paths).
Dead word = a mixed word all of whose 16 pads are reserved.
Also the same deficiency for nrand random K_mix of the same size.
"""
import sys, struct, random
def main():
    f=open(sys.argv[1],'rb'); nrand=int(sys.argv[2]) if len(sys.argv)>2 else 0
    assert f.read(8)[:5]==b'HNKX4'
    u=lambda: struct.unpack('<Q',f.read(8))[0]
    nlog,ll0,ll1,A,P,start,fb,FL,np0,np1,hp,lp1,nf=[u() for _ in range(13)]
    fs=[u() for _ in range(nf)]
    nmix=u(); raw=f.read(32*nmix); pi={}
    for i in range(nmix):
        pos,pad=struct.unpack_from('<QQ',raw,32*i); pi[pos]=pad
    f.seek(16*A,1); nch=u(); f.seek(16*nch,1); q0=u(); f.seek(8*q0,1); q1=u()
    N=1<<nlog; lanes0=1<<ll0
    nu=hp+sum(fs[:ll0])+q0; res=lanes0*(nu+1)
    dl=(hp+sum(fs[:ll0]))+2+sum(fs[ll0:])+q0+q1
    nmb=(N-fb)//FL; padblocks=P//FL; want=dl-padblocks
    noK = want>nmb or res>P
    kmix_n=min(max(want,0),nmb)
    mixed_words=[w for w in range(fb//lanes0,N//lanes0)]
    dead=[w for w in mixed_words if all(pi[lanes0*w+l]<res for l in range(lanes0))]
    minfree=min(sum(1 for l in range(lanes0) if pi[lanes0*w+l]>=res) for w in mixed_words)
    # users per pad, per final lane rule check
    def deficiency(kmix):
        left=[]
        for w in range(nu+1,P//lanes0): left.append([lanes0*w+l for l in range(lanes0)])
        for b in range(nmb):
            base=fb+FL*b
            if b in kmix:
                for w in range(FL//lanes0): left.append(sorted({pi[base+lanes0*w+l] for l in range(lanes0) if pi[base+lanes0*w+l]>=res}))
            else:
                left.append(sorted({pi[base+c] for c in range(FL) if pi[base+c]>=res}))
        mr={}; ml=[None]*len(left)
        for i,nb in enumerate(left):
            for r in nb:
                if r not in mr: mr[r]=i; ml[i]=r; break
        for i in range(len(left)):
            if ml[i] is not None: continue
            # BFS augmenting path
            par={}; seenl={i}; frontier=[i]; end=None
            while frontier and end is None:
                nxt=[]
                for a in frontier:
                    for r in left[a]:
                        if r in par: continue
                        par[r]=a
                        if r not in mr: end=r; break
                        b=mr[r]
                        if b not in seenl: seenl.add(b); nxt.append(b)
                    if end is not None: break
                frontier=nxt
            if end is None: continue
            r=end
            while True:
                a=par[r]; prev=ml[a]; mr[r]=a; ml[a]=r
                if a==i: break
                r=prev
        return len(left)-sum(1 for x in ml if x is not None), len(left)
    canon=set(range(kmix_n))
    d,nl=deficiency(canon)
    deadK=[w for w in dead if (lanes0*w-fb)//FL in canon]
    out=f"MATCH N=2^{nlog} data={A} pads={P} nu={nu} reserve={res} spendable={P-res} del={dl} mixed_blocks={nmb} K_mix={kmix_n}{' NO-K-prime(|K_U|<del)' if noK else ''} left={nl} deficiency={d} dead_words_all={len(dead)} dead_words_Kmix={len(deadK)} min_free_pads_of_a_word={minfree}"
    if nrand and kmix_n<nmb:
        rnd=random.Random(12345); ds=[]
        for _ in range(nrand): ds.append(deficiency(set(rnd.sample(range(nmb),kmix_n)))[0])
        out+=f" random_Kmix_deficiency_max={max(ds)} (of {nrand})"
    print(out)
main()
