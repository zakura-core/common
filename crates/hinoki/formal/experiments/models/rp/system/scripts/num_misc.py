from fractions import Fraction as Fr
from math import comb, log2
def l2(x): return log2(x.numerator)-log2(x.denominator)
print("== position events (uniform distinct positions): level-1 set contains [0,16) / [0,32)")
for name,rows,q,low in (("2^13",2**13,33,32),("2^13",2**13,33,16),("2^16",2**17,28,16),("2^17",2**18,28,16)):
    p=Fr(comb(rows-low,q-low),comb(rows,q)); print(f"N={name}: level-1 rows {rows}, {q} queries, contains [0,{low}): 2^{l2(p):.2f}")
print("all seven fold challenges Boolean (x_0 in {1}, x_1..x_6 in {0,1}): 2^%.2f"%(log2(1/(2**128-1))+6*log2(2/2**128)))
print("== TB-type events (t whole blocks on t+1 pads), union-bound term C(B,t) C(SEL,t+1) ((t+1)/CAND)^(128 t)")
for B,t in ((29,7),(29,8),(242,7),(896,7)):
    for nm,SEL,C in (("stock",3072,3048),("P_80",1792,1778)):
        v=log2(comb(B,t))+log2(comb(SEL,t+1))+128*t*log2((t+1)/C)
        print(f"B={B} t={t} {nm}: 2^{v:.1f}")
print("ratio of any event 'E given mixed coordinates fall into a given set of tau selectable pads': (3048/1778)^E = 2^(%.4f E)"%log2(3048/1778))
print("== Theorem P leading event under the stock candidate list without a reserve (for comparison): C(W,2) 3072/3048^32")
for B in (29,242,896):
    W=8*B
    print(f"B={B}: stock 2^{l2(Fr(comb(W,2)*3072,3048**32)):.3f}; P_80 2^{l2(Fr(comb(W,2)*1792,1778**32)):.3f}; P_64 2^{l2(Fr(comb(W,2)*2048,2032**32)):.3f}")
print("== counting bound of Proposition CAP at N = 2^18 (recovery ladder; view_count 2952, 38 / 28 queries, 2048 final words)")
vc=2952; q0=38; q1=28; fw=2048
deep=vc-2-14-2-16*q0-7*q1-fw
print("DEEP values:",deep)
rmax=2+14+2+16*q0+deep+10+8*min(q1,10)
print("rows not identically zero on the reserve [0,1280): at most",rmax)
for B in (1000,1200,1485,1563,1600,1668,1669,1700,1778):
    Z=2048-24-B; need=vc+q1-(q1+5+Z+1)
    print(f"B={B} data<={128*B}: n-k* = {need}; bound 1792 + {rmax} = {1792+rmax}; forced deficit >= {max(0,need-1792-rmax)}")
