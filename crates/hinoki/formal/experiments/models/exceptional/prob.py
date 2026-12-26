# Exact probabilities (Recovery: 37 distinct of 2^17, 28 distinct of 2^16) of the identity-driven events.
from fractions import Fraction as Fr
from math import comb, log2
from itertools import product
N0,q0,N1,q1=1<<17,37,1<<16,28
def L(x): return "2^%.2f"%log2(x) if x>0 else "0"
def hyp_ge(N,q,M,k):   # P[at least k of the q positions in a fixed M-set]
    return sum(Fr(comb(M,i)*comb(N-M,q-i),comb(N,q)) for i in range(k,min(M,q)+1))
def none_in(N,q,M): return Fr(comb(N-M,q),comb(N,q))
def all_in(N,q,k): return Fr(comb(N-k,q-k),comb(N,q))      # k specific positions all opened
print("T1  some opened level-0 position < 16 (level-1 row 0/1 loses 1 dim per position, or alias identity):",float(1-none_in(N0,q0,16)),L(1-none_in(N0,q0,16)))
print("    some opened level-0 position < 8:",float(1-none_in(N0,q0,8)))
print("T2  level-1 row 0 or 1 opened (8 level-0 rows of octet 0/1 at 15):",float(1-none_in(N1,q1,2)),L(1-none_in(N1,q1,2)))
pa=2*(Fr(q1,N1))*(1-none_in(N0,q0,8)) - (all_in(N1,q1,2))*(1-none_in(N0,q0,8))**2  # approx union (the two octets are not independent; exact below)
# exact joint law of (n0,n1,n2,n3) = counts of Q0 in octets 0,1,2,3 and Q1 pattern on rows 0..3
def multi(counts):   # P[exactly counts[i] of Q0 in octet i, i=0..3]
    r=q0-sum(counts)
    if r<0: return Fr(0)
    num=comb(N0-32,r)
    for c in counts: num*=comb(8,c)
    return Fr(num,comb(N0,q0))
def patt(pat):       # P[Q1 ∩ {0,1,2,3} = pat]
    k=sum(pat); return Fr(comb(N1-4,q1-k),comb(N1,q1))
ev={k:Fr(0) for k in ["view_identity_shell<=1 (beyond octet type)","lvl1_row01_reduced","lvl1_row23_reduced","any_lvl1_reduced_shell<=1","S_row0","S_row1","S_row23","S_any_shell<=1","lvl0_some_row_15_shell<=1","any_row_reduced_shell<=1"]}
for cnt in product(range(9),repeat=4):
    pc=multi(cnt)
    if pc==0: continue
    n=[min(c,7) for c in cnt]   # dim of span of a(p) mod e1 (general position, generic e1)
    for pat in product((0,1),repeat=4):
        p=pc*patt(pat)
        r=[None]*4   # r_x of level-1 rows 0..3 (None if opened)
        if not pat[0]: r[0]=7-n[0]
        if not pat[1]: r[1]=7-n[1]
        if pat[2]+pat[3]==1:
            x=2 if pat[3] else 3; r[x]=7-min(7,n[2]+n[3])
        elif pat[2]+pat[3]==0:
            d=max(0,n[2]+n[3]-7); r[2]=r[3]=7-d
        ident=(pat[0] and cnt[0]>0) or (pat[1] and cnt[1]>0) or (pat[2] and pat[3] and cnt[2]+cnt[3]>0) or (pat[2]+pat[3]==1 and n[2]+n[3]>7)
        # level-0 rows of octets 0..3 at 15 (some unopened row of the octet exists iff cnt<8)
        l0=False
        if cnt[0]<8 and (pat[0] or n[0]>=7): l0=True
        if cnt[1]<8 and (pat[1] or n[1]>=7): l0=True
        for P in (2,3):
            if cnt[P]<8:
                if pat[2] and pat[3]: l0=True
                elif pat[2]+pat[3]==1 and n[2]+n[3]>=7: l0=True
                elif pat[2]+pat[3]==0 and n[P]>=7: l0=True
        l1=any(x is not None and x<7 for x in r)
        if ident: ev["view_identity_shell<=1 (beyond octet type)"]+=p
        if any(r[i] is not None and r[i]<7 for i in (0,1)): ev["lvl1_row01_reduced"]+=p
        if any(r[i] is not None and r[i]<7 for i in (2,3)): ev["lvl1_row23_reduced"]+=p
        if l1: ev["any_lvl1_reduced_shell<=1"]+=p
        if r[0]==0: ev["S_row0"]+=p
        if r[1]==0: ev["S_row1"]+=p
        if r[2]==0 or r[3]==0: ev["S_row23"]+=p
        if any(x==0 for x in r): ev["S_any_shell<=1"]+=p
        if l0: ev["lvl0_some_row_15_shell<=1"]+=p
        if l0 or l1: ev["any_row_reduced_shell<=1"]+=p
for k,v in ev.items(): print("%-45s %.6e  %s"%(k,float(v),L(v)))
# octet events anywhere (2^14 octets): exactly 7 opened (the 8th row has r=15), 8 opened (view identity)
def octet_ge(k):   # P[some octet has >= k opened] by inclusion-exclusion truncated: exact first term and Bonferroni bounds
    M=N0//8
    s1=M*hyp_ge(N0,q0,8,k)
    # second Bonferroni term: two distinct octets both >= k
    s2=Fr(0)
    for i in range(k,9):
        for j in range(k,9):
            if i+j<=q0: s2+=Fr(comb(8,i)*comb(8,j)*comb(N0-16,q0-i-j),comb(N0,q0))
    s2*=comb(M,2)
    return s1-s2,s1
lo,hi=octet_ge(7); print("some octet with >=7 opened: in [%s, %s]"%(L(lo),L(hi)))
lo,hi=octet_ge(8); print("some octet fully opened (extra view identity): in [%s, %s]"%(L(lo),L(hi)))
print("P[>=7 of Q0 in [0,8)] =",L(hyp_ge(N0,q0,8,7)),"  P[>=7 in [16,32)] =",L(hyp_ge(N0,q0,16,7)))
# level-1-only saturations: both rows 2,3 opened (16 level-0 rows at 15); rows 4..7 all opened
print("rows 2,3 both opened:",L(all_in(N1,q1,2)),"  rows 4..7 all opened:",L(all_in(N1,q1,4)))
# shells c>=2, class-S level-1 row, under GC (uniform matroid on the shell).  Necessary condition with j opened
# rows in the shell (j<2^c): for every set T of 2^c-j-1 octets, the positions outside T number >= 7, hence
# total positions in the shell region >= ceil(7*2^c/(j+1)).
tot=Fr(0)
for c in range(2,8):
    sc=Fr(0)
    for j in range(0,1<<c):
        need=-(-7*(1<<c)//(j+1))
        if need>q0 or j>q1: continue
        pj=Fr(comb(1<<c,j)*comb(N1-(1<<c),q1-j),comb(N1,q1))
        sc+=pj*hyp_ge(N0,q0,8<<c,need)
    print("  shell %d: bound on P[class-S level-1 row in shell] <= %s"%(c,L(sc))); tot+=sc
print("sum over shells 2..7:",L(tot))
print("P[some unopened row class S] in [%s, %s]  = %.4e .. %.4e"%(L(ev["S_any_shell<=1"]),L(ev["S_any_shell<=1"]+tot),float(ev["S_any_shell<=1"]),float(ev["S_any_shell<=1"]+tot)))
# any reduction at all in shells >=2 (needs saturation: >= 2^c points among rows of shell and octets of shell, and at least one level-0 point or all rows)
tot2=Fr(0)
for c in range(2,8):
    sc=Fr(0)
    for j in range(0,(1<<c)+1):
        if j>q1: continue
        pj=Fr(comb(1<<c,j)*comb(N1-(1<<c),q1-j),comb(N1,q1))
        need=max(0,(1<<c)-j)
        sc+=pj*(hyp_ge(N0,q0,8<<c,need) if need>0 else 1)
    print("  shell %d: bound on P[shell saturated: #opened rows + #opened positions >= 2^c] <= %s"%(c,L(sc))); tot2+=sc
print("sum:",L(tot2))
