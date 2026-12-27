# exact probabilities (rationals) of the forced configurations under the honest distribution, PAD_WORDS = 3072
from fractions import Fraction as Fr
from math import comb, log2
PADS=3072; CAND=3048
def lg(x): 
    x=Fr(x); return log2(x.numerator)-log2(x.denominator)
geos={ 'ks13  3,692 (2^13)':(13,3692,58,13,33,13), 'js2  30,916 (2^16)':(16,30916,38,18,28,17), 'orc  34,525 (2^16)':(16,34525,38,18,28,17),
       'sap  51,931 (2^16)':(16,51931,38,18,28,17), 'pay  62,280 (2^16)':(16,62280,38,18,28,17), 'js5  69,332 (2^17)':(17,69332,38,19,28,18),
       'p100 100,656 (2^17)':(17,100656,38,19,28,18), 'ksv 114,581 (2^17)':(17,114581,38,19,28,18)}
def c_lane(lam,nclear): # admissible clear pads for final lane lam: pads < nclear, pad mod 128 != lam
    return nclear - len(range(lam,nclear,128))
def ppos(b,Q0,LP0):  # all of 0..2^b-1 among the Q0 distinct uniform level-0 positions
    P0=1<<LP0; n=1<<b
    return Fr(comb(P0-n,Q0-n),comb(P0,Q0)) if n<=Q0 else Fr(0)
def psub(lanes,nclear):
    p=Fr(1)
    for lam in lanes: p*=Fr(c_lane(lam,nclear),CAND)
    return p
print("family CAP(b): level-0 positions {0..2^b-1} all opened  AND  some mixed block has all 128 pads below 16*2^b ; generic challenges")
print("family BOOL(g,b): additionally the last g fold challenges in {0,1}; a sub-block of 128/2^g lanes captured")
for name,(logn,data,Q0,LP0,Q1,LP1) in geos.items():
    N=1<<logn; start=N-data; fb=start-start%128; B=N//128-fb//128
    best=None; rows=[]
    for b in range(0,6):
        pp=ppos(b,Q0,LP0)
        if pp==0: continue
        nclear=16<<b
        for g in range(0,8):
            # the Boolean patterns of the last g folds (fold f <-> bit f of the final lane); fold 0 can only be 1 (0 is rejected)
            tot=Fr(0)
            for pat in range(1<<g):
                if g==7 and pat%2==0: continue
                lanes=[lam for lam in range(128) if (lam>>(7-g))==pat]
                p1=psub(lanes,nclear)
                m=max(1,min(B,int(1/p1)))  # Bonferroni lower bound for "some block" on m of the B blocks (pair probability <= p1^2 by injectivity)
                tot+= m*p1 - Fr(m*(m-1),2)*p1*p1
            pr=pp*tot*Fr(1,2**(128*g))
            rows.append((b,g,lg(pp),lg(tot),lg(pr)))
            if best is None or lg(pr)>best[2]: best=(b,g,lg(pr))
    print(f"{name}: mixed blocks B={B}")
    for g in range(8):
        print("   g=%d Boolean folds: "%g + "  ".join("b=%d: 2^%.1f"%(b,l) for (b,gg,_,_,l) in rows if gg==g))
    print("   best: b=%d g=%d  log2 Pr = %.2f ; best with generic challenges (g=0): %.2f"%(best[0],best[1],best[2],max(l for (b,g,_,_,l) in rows if g==0)))
# all seven folds Boolean and level-0 position 0 (clearview L1), for comparison
for name,(logn,data,Q0,LP0,Q1,LP1) in geos.items():
    N=1<<logn; start=N-data; fb=start-start%128; B=N//128-fb//128
    # x_0=1 (2^-128), x_1..x_6 in {0,1} (2^-127 each); position 0 opened; some block's selected coordinate uses a pad below 16
    pr=Fr(1,2**128)*Fr(1,2**(127*6))*Fr(Q0,1<<LP0)
    print(f"{name}: seven Boolean folds and level-0 position 0: log2 <= {lg(pr):.1f} (times Pr[a selected word uses a pad below 16] ~ 1-exp(-16B/3048) = {1-(1-16/3048)**B:.2f})")
# non-general position sets (L4): a level-0 position below 8 with level-1 position 0, or 8..15 with 1
for (logn,Q0,LP0,Q1,LP1) in [(13,58,13,33,13),(16,38,18,28,17),(17,38,19,28,18)]:
    P0=1<<LP0; P1=1<<LP1
    a=1-Fr(comb(P0-8,Q0),comb(P0,Q0)); q=Fr(Q1,P1)
    # union of two events (A1: some p<8 and 0 in L1; A2: some p in 8..15 and 1 in L1); upper bound by sum, lower by sum minus product
    print(f"N=2^{logn}: Pr[L4 non-general] ~ 2 * {lg(a*q):.2f} = 2^{lg(2*a*q):.2f} ; expected in 10^4/10^3/200 samples: {float(2*a*q)*1e4:.2f} / {float(2*a*q)*1e3:.4f} / {float(2*a*q)*200:.5f}")
# family TB (measured law at ks13: j whole mixed blocks whose 128 j coordinates lie in t pads leak 8j - 44 - t dimensions, j >= 6):
# union bound over (set of j blocks, set of t pads) of Pr[all 128 j coordinates use pads of the set] <= C(B,j) C(3072,t) (t/3048)^(128 j)
from math import lgamma, log
def lc(n,k): return (lgamma(n+1)-lgamma(k+1)-lgamma(n-k+1))/log(2)
best=None
for j in range(6,30):
    for t in range(j+1,8*j-44):
        v=lc(29,j)+lc(3072,t)+128*j*log2(t/3048)
        if best is None or v>best[0]: best=(v,j,t)
print("ks13 family TB: largest union-bound term 2^%.0f at j=%d blocks, t=%d pads"%best)
