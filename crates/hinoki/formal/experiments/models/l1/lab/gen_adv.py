# adversarial position families for the level-1 lab; one job per line: exp tag args
import random
rnd=random.Random(20261226)
jobs=[]; seq=[0]
def job(tag,p0,p1,hi=True,mix=4):
    i=seq[0]; seq[0]+=1
    p0=sorted(set(p0)); p1=sorted(set(p1))
    assert len(p0)<=37 and len(p1)<=28, (tag,len(p0),len(p1))
    assert all(0<=p<1<<17 for p in p0) and all(0<=y<1<<16 for y in p1)
    a=f"-cseed {40000+i} -qseed {41000+i} -sseed {42000+i} -posseed {43000+i} -pseeds "+",".join(str(50000+8*i+k) for k in range(mix))
    if hi: a+=" -hi"
    a+=" -p0 "+(",".join(map(str,p0)) if p0 else "-")+" -p1 "+(",".join(map(str,p1)) if p1 else "-")
    jobs.append(f"E2_adv {tag} {a}")
def octs(counts,base_oct):  # counts[i] positions in octet base_oct+i (random within octet)
    out=[]
    for i,n in enumerate(counts): out+= [8*(base_oct+i)+t for t in rnd.sample(range(8),n)]
    return out
# A alias shells -1,0
for n in range(1,9):
    job(f"A_oct0_n{n}",octs([n],0),[]); job(f"A_oct1_n{n}",octs([n],1),[])
for (n,m) in [(3,4),(7,7),(8,8),(6,7),(7,8),(1,1)]: job(f"A_both_{n}_{m}",octs([n,m],0),[])
for n in (1,3,7,8): job(f"A_oct0_n{n}_row0open",octs([n],0),[0]); job(f"A_oct1_n{n}_row1open",octs([n],1),[1])
job("A_oct0_n5_row1open",octs([5],0),[1]); job("A_oct1_n6_row0open",octs([0,6],0),[0]); job("A_rows01open_oct_4_4",octs([4,4],0),[0,1])
# B shell 1
for (a,b) in [(1,0),(4,4),(7,1),(7,3),(7,7),(8,8),(8,5),(5,8),(8,0),(7,0),(6,6),(4,3)]: job(f"B_none_{a}_{b}",octs([a,b],2),[])
for (a,b) in [(1,0),(0,1),(2,2),(3,4),(7,0),(4,4),(8,1),(0,7),(3,3)]: job(f"B_row3open_{a}_{b}",octs([a,b],2),[3])
for (a,b) in [(1,0),(0,1),(3,4),(6,2)]: job(f"B_row2open_{a}_{b}",octs([a,b],2),[2])
job("B_bothopen_3_2",octs([3,2],2),[2,3]); job("B_bothopen_8_8",octs([8,8],2),[2,3])
# C..F shells 2..5 random (biased to saturation)
def shellcfg(c,k):
    size=1<<c
    j=rnd.randint(max(0,size-37) if size>37 else 0,min(size-1,28))
    if rnd.random()<0.5 and size-j<=37: occ=min(size, size-j+rnd.randint(-1,2))
    else: occ=rnd.randint(1,min(size,37))
    occ=max(1,min(occ,size,37))
    rows=rnd.sample(range(size,2*size),j); oc=rnd.sample(range(size,2*size),occ)
    budget=37-occ; counts={P:1 for P in oc}
    mode=rnd.random()
    while budget>0:
        P=rnd.choice(oc)
        if counts[P]<8 and (mode<0.7 or counts[P]<7): counts[P]+=1; budget-=1
        if rnd.random()<0.05: break
        if all(v==8 for v in counts.values()): break
    p0=[]
    for P,n in counts.items(): p0+=[8*P+t for t in rnd.sample(range(8),n)]
    return p0,rows
for c,cnt in ((2,34),(3,24),(4,16),(5,12)):
    for k in range(cnt):
        p0,rows=shellcfg(c,k); job(f"S{c}_rand{k:02d}",p0,rows)
# hand-built shell 2 (cf. B2b, B2c, C11, C18)
job("S2_B2b",list(range(32,39))+list(range(40,47)),[4,5]); job("S2_B2c",list(range(32,39))+list(range(40,46)),[4,5])
job("S2_C11",[33],[4,5,6]); job("S2_C18",[33,41],[4,5]); job("S2_all4oct_7each",octs([7,7,7,7],4),[]); job("S2_all4oct_8each",octs([8,8,8,8],4),[])
job("S2_3rows_oct7x4",octs([7,7,7,7],4),[4,5,6]); job("S2_1row_777",octs([7,7,7],4),[7])
# G shells 6, 7
r6=rnd.sample(range(64,128),28)
job("S6_j28_36oct",[8*P+rnd.randrange(8) for P in rnd.sample(range(64,128),36)],r6)
job("S6_j28_37oct",[8*P+rnd.randrange(8) for P in rnd.sample(range(64,128),37)],r6)
job("S6_j28_18oct_x2",sum([[8*P+t for t in rnd.sample(range(8),2)] for P in rnd.sample(range(64,128),18)],[]),r6)
job("S6_j27_37oct",[8*P+rnd.randrange(8) for P in rnd.sample(range(64,128),37)],r6[:27])
job("S7_j28_37oct",[8*P+rnd.randrange(8) for P in rnd.sample(range(128,256),37)],rnd.sample(range(128,256),28))
job("S7_j28_5oct_x7",sum([[8*P+t for t in rnd.sample(range(8),7)] for P in rnd.sample(range(128,256),5)],[]),rnd.sample(range(128,256),28))
job("S5_j28_5oct_x7",sum([[8*P+t for t in rnd.sample(range(8),7)] for P in rnd.sample(range(32,64),5)],[]),rnd.sample(range(32,64),28))
job("S5_j28_4oct_x8",sum([[8*P+t for t in range(8)] for P in rnd.sample(range(32,64),4)],[]),rnd.sample(range(32,64),28))
# H octets
job("O7_high",list(range(8000,8007)),[]); job("O8_high",list(range(8000,8008)),[])
job("O8_x4_high",sum([list(range(8*P,8*P+8)) for P in (1000,1001,5000,16383)],[]),[])
job("O7_x5_high",sum([[8*P+t for t in rnd.sample(range(8),7)] for P in (700,701,3000,9000,16000)],[]),[])
job("O7_lowshells",octs([7],0)+octs([7],2)+octs([7],5)+octs([7],9)+octs([7],100),[])
job("O8_adjacent4",list(range(80000,80032)),[])
# I consecutive runs
for s in (0,5,16,100,2040,4090,50000,131035): job(f"I_p0run_{s}",list(range(s,s+37)),[])
for s in (0,1,2,100,250,256,500,40000,65508): job(f"I_p1run_{s}",[],list(range(s,s+28)))
for (s0,s1) in ((0,0),(16,2),(64,8),(2048,256),(8000,1000),(8000,8000),(50000,50000>>3)): job(f"I_bothrun_{s0}_{s1}",list(range(s0,s0+37)),list(range(s1,s1+28)))
# J positions shared between the trees
Y=sorted(rnd.sample(range(512,16384),28))
job("J_oct_eq_row",[8*y+rnd.randrange(8) for y in Y]+[8*y+7-rnd.randrange(1) for y in Y[:9]],Y,hi=True)
job("J_pos_eq_row",Y+rnd.sample(range(16384,65536),9),Y)
P0=sorted(rnd.sample(range(1<<17),37))
job("J_row_eq_pos_shr3",P0,[p>>3 for p in P0[:28]]); job("J_row_eq_pos_shr1",P0,[p>>1 for p in P0[:28]]); job("J_row_eq_pos_low16",P0,sorted(set(p&0xffff for p in P0))[:28])
Yl=sorted(rnd.sample(range(0,256),28))
job("J_low_oct_eq_row",[8*y+rnd.randrange(8) for y in Yl]+[8*y+rnd.randrange(8) for y in Yl[:9]],Yl,hi=False)
job("J_low_pos_eq_row",Yl+rnd.sample(range(0,256),9),Yl,hi=False)
job("J_row_x8",[8*y for y in Y]+[8*y+1 for y in Y[:9]],[y for y in Y])
# K cosets / subspaces
def span(base,vs):
    out=[base]
    for v in vs: out+= [o^v for o in out]
    return out
job("K_p0_randcoset5",span(rnd.randrange(1<<17),[rnd.randrange(1,1<<17) for _ in range(5)]),[])
job("K_p0_aligned32",span(70000&~31,[1,2,4,8,16]),[])
job("K_p0_bits8_12",span(77,[1<<k for k in range(8,13)]),[])
job("K_p0_subspace_hi",span(0,[1<<k for k in range(12,17)]),[])
job("K_p0_mult2048",[i*2048 for i in range(37)],[]); job("K_p0_mult256",[i*256 for i in range(37)],[]); job("K_p0_mult8",[i*8 for i in range(37)],[])
job("K_p0_mult2048_off5",[i*2048+5 for i in range(37)],[])
job("K_p1_randcoset4",[],span(rnd.randrange(1<<16),[rnd.randrange(1,1<<16) for _ in range(4)]))
job("K_p1_aligned16",[],span(40000&~15,[1,2,4,8])); job("K_p1_hibits",[],span(3,[1<<k for k in range(12,16)]))
job("K_p1_mult256",[],[i*256 for i in range(28)]); job("K_p1_mult256_off1",[],[i*256+1 for i in range(28)]); job("K_p1_bits8_11",[],span(0,[1<<k for k in range(8,12)]))
job("K_both_coset",span(8*5000,[1,2,4,8,16]),span(5000&~15,[1,2,4,8]))
job("K_both_mult",[i*2048 for i in range(37)],[i*256 for i in range(28)])
job("K_both_subspace",span(0,[1<<k for k in range(12,17)]),span(0,[1<<k for k in range(9,13)]))
job("K_both_low_subspace",span(0,[1,2,4,8,16]),span(0,[1,2,4,8]),hi=True)
# L dense low-index sets
k=0
for hi0 in (64,128,256,512,2048,4096):
    for hi1 in (32,64,128,256,512):
        for rep in range(1 if (hi0>512) else 2):
            job(f"L_p0lt{hi0}_p1lt{hi1}_{rep}",rnd.sample(range(hi0),37),rnd.sample(range(hi1),28),hi=False)
for hi0 in (64,256,2048): job(f"L_p0lt{hi0}_p1rand",rnd.sample(range(hi0),37),[])
for hi1 in (32,64,256): job(f"L_p0rand_p1lt{hi1}",[],rnd.sample(range(hi1),28))
open('jobs_E2.txt','w').write("\n".join(jobs)+"\n"); print(len(jobs))
