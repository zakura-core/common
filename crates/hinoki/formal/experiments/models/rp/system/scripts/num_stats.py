#!/usr/bin/env python3
# rp-system: exact numbers for rule P_80 versus the stock rule (PAD_WORDS = 3072, 128 final lanes).
# Ideal law: per final lane an independent uniform injection of the lane's B positions into its candidates.
from fractions import Fraction as Fr
from math import comb, log2, exp, lgamma, log
PAD=3072; FL=128
CIRC=[("ks-auth",13,3692),("js2",16,30916),("orchard",16,34525),("sapling",16,51931),("pay1",16,62280),("js5",17,69332),("pay2",17,100656),("ks-valid",17,114581)]
def l2(x): # log2 of a Fraction, safe for huge/small
    return log2(x.numerator)-log2(x.denominator) if x>0 else float('-inf')
def lay(logn,data,pad=PAD):
    N=1<<logn; start=N-data; fb=start-start%FL
    return dict(N=N,start=start,fb=fb,kb=fb//FL,B=(N-fb)//FL,Z=fb//FL-pad//FL)
def cand_stock(lane): return [p for p in range(PAD) if p%FL!=lane]
def cand_P(lane,res=1280): return [p for p in range(res,PAD) if p%FL!=lane]
print("== 1. candidate lists")
for name,f in (("stock",cand_stock),("P_80",cand_P)):
    sizes={len(f(l)) for l in range(FL)}
    print(name,"candidates per lane:",sizes)
CS=3048; CP=1778

print("\n== 2. sampler bias: exact max likelihood ratio of the real sampler (u64 mod remaining) against the ideal per-lane injection")
def bias(B,C):
    # per draw with n = remaining: Pr[u mod n = j] in {floor(2^64/n), ceil(2^64/n)}/2^64; ratio to 1/n at most ceil(2^64/n) n / 2^64
    up=Fr(1); lo=Fr(1)
    for i in range(B):
        n=C-i
        up*=Fr(-(-(1<<64)//n)*n,1<<64)
        lo*=Fr(((1<<64)//n)*n,1<<64)
    return up**FL, lo**FL
for name,logn,data in CIRC:
    B=lay(logn,data)['B']
    us,ls=bias(B,CS); up,lp=bias(B,CP)
    print(f"{name:9s} B={B:4d}  stock: max ratio-1 = 2^{l2(us-1):.3f}, 1-min ratio = 2^{l2(1-ls):.3f} | P_80: max ratio-1 = 2^{l2(up-1):.3f}, 1-min ratio = 2^{l2(1-lp):.3f}   (largest remaining {CS} -> {CP})")
print("per-draw worst case: remaining n: ratio <= 1 + n/2^64; n = 3048: 2^%.3f ; n = 1778: 2^%.3f"%(log2(3048)-64,log2(1778)-64))
B=1778
up,lp=bias(B,CP); print("P_80 at lane capacity B = 1778 (largest data size accepted at N = 2^18): max ratio-1 = 2^%.3f"%l2(up-1))

print("\n== 3. pad collisions inside a word / a block (two coordinates of different final lanes on the same pad)")
for name,C,SEL in (("stock",CS,3072),("P_80",CP,1792)):
    common=SEL-2*(SEL//FL)
    p=Fr(common,C*C)
    print(f"{name}: Pr[two given coordinates of one block share a pad] = {common}/{C}^2 = 1/{float(1/p):.2f}")
    print(f"   expected colliding pairs: word (16 coords) {float(120*p):.5f}; block (128 coords) {float(8128*p):.4f}")
    # exact expected number of distinct pads in a word / block: each pad is a candidate of all lanes but its own
    def distinct(lanes): # lanes: list of final lanes of the coordinate set (one coordinate per lane)
        tot=Fr(0)
        for r in range(FL):
            k=len([l for l in lanes if l!=r])
            tot+=Fr(SEL,FL)*(1-(1-Fr(1,C))**k)
        return tot
    print(f"   expected distinct pads: word {float(distinct(list(range(16)))):.4f} of 16; block {float(distinct(list(range(128)))):.3f} of 128")
    # probability that a word has all 16 pads distinct
    # exact via inclusion is heavy; first-order: 1 - pairs
    print(f"   Pr[a word has a repeated pad] <= {float(120*p):.5f}; Pr[a block has a repeated pad] ~ 1 - exp(-{float(8128*p):.3f}) = {1-exp(-float(8128*p)):.4f}")

print("\n== 4. load of a selectable pad (number of mixed coordinates on it): Binomial(127, B/C); mean; coordinates per selectable pad")
for name,logn,data in CIRC:
    B=lay(logn,data)['B']
    print(f"{name:9s} B={B:4d}: stock mean {127*B/CS:6.2f} (128B/3072 = {128*B/3072:6.2f}), P_80 mean {127*B/CP:6.2f} (128B/1792 = {128*B/1792:6.2f}); lane fill B/C: stock {B/CS:.3f}, P_80 {B/CP:.3f}")

print("\n== 5. expected number of distinct selected pads met by the mixed coordinates of one lane of an opened row")
def dist_lanes(lanes,B,C,lo):
    tot=0.0
    for p in range(lo,PAD):
        k=len([l for l in lanes if l!=p%FL])
        tot+=1-(1-B/C)**k
    return tot
for name,logn,data in CIRC:
    B=lay(logn,data)['B']
    l0=[16*lp for lp in range(8)]   # level-0 lane 0: final lanes = 0 mod 16
    l1=list(range(16))              # level-1 lane 0: final lanes 0..15
    print(f"{name:9s} B={B:4d}: level-0 lane (8 B = {8*B} mixed coords): stock {dist_lanes(l0,B,CS,0):7.1f}, P_80 {dist_lanes(l0,B,CP,1280):7.1f} | level-1 lane (16 B = {16*B}): stock {dist_lanes(l1,B,CS,0):7.1f}, P_80 {dist_lanes(l1,B,CP,1280):7.1f}")

print("\n== 6. matching slack of the requirement systems (groups to match against selectable pads outside the proof's reserve)")
SL={13:130,16:108,17:110}
for name,logn,data in CIRC:
    B=lay(logn,data)['B']
    if logn==13:
        g_s=(192-80)+8*B; g_p=(192-80)+8*B   # system (W)
        sp_s=3072-1280; sp_p=1792
    else:
        kap=SL[logn]-24
        g_s=(192-64)+8*kap+(B-kap); g_p=(192-80)+8*kap+(B-kap)
        sp_s=3072-1024; sp_p=1792
    print(f"{name:9s}: stock (reserve inside the candidates) groups {g_s} of {sp_s} spendable, free {sp_s-g_s}; P_80 groups {g_p} of {sp_p}, free {sp_p-g_p}")

print("\n== 7. malicious interactive verifier, all seven fold challenges 1 (final word of block b = m[128 b + 127])")
for name,logn,data in CIRC:
    L=lay(logn,data); B=L['B']
    q0={13:58,16:38,17:38}[logn]; q1={13:33,16:28,17:28}[logn]
    b0=1<<(q0.bit_length()-1); b1=1<<(q1.bit_length()-1)
    clear_low0={p for p in range(16*b0)}
    clear_low1={128*k+16*lp+15 for k in range(b1) for lp in range(8) if 128*k+16*lp+15<PAD}
    clear_fin={128*k+127 for k in range(24)}
    out=[]
    for nm,cand in (("stock",set(cand_stock(127))),("P_80",set(cand_P(127)))):
        r0=len(cand&set(range(16))); a=len(cand&clear_low0); b=len(cand&clear_low1); c=len(cand&(clear_low0|clear_low1|clear_fin)); C=len(cand)
        # number of data words exposed ~ hypergeometric: the lane-127 injection of B positions into C candidates
        pr=lambda t: 1-float(Fr(comb(C-t,B),comb(C,B))) if t>0 else 0.0
        out.append(f"{nm}: row 0 only {r0}/{C} (Pr[>=1 word] {pr(r0):.3f}); level-0 rows [0,{q0}) {a}/{C} ({pr(a):.3f}, mean {B*a/C:.1f} words); level-1 rows [0,{q1}) {b}/{C} ({pr(b):.3f}, mean {B*b/C:.1f}); all three {c}/{C} ({pr(c):.4f}, mean {B*c/C:.1f})")
    print(f"{name:9s} B={B}: "+" || ".join(out))

print("\n== 8. the failure families of rankstmt.md section 6 under P_80")
print("SH(b), CAP(b), BOOL(g,b) need mixed coordinates whose pads lie below 16*2^b <= 512 (b <= 5): number of P_80 candidates below 512 =",len([p for p in cand_P(0) if p<512]),"-> probability 0 under P_80")
# what would be needed instead: pads >= 1280 in the clear from level-0 rows [0,2^b): 16*2^b > 1280 needs 2^b >= 128 > Q0
print("pads >= 1280 are in the clear from low level-0 rows only if [0,128) is opened: Q0 = 58 / 38 / 38 < 128")

print("\n== 9. dead words: Pr[a given mixed word has all 16 pads in the proof's reserve]")
for nm,s,C in (("stock, R0 (973 pads; at most 966 of 3048 candidates of a lane), N=2^16",966,CS),("stock, R0 at 2^17 (975)",975,CS),("stock, R0 at 2^13 (1236)",1236,CS),("stock, reserve [0,1024) (1016)",1016,CS),("stock, reserve [0,1280) (1270)",1270,CS)):
    print(f"{nm}: ({s}/{C})^16 = 2^{16*log2(s/C):.3f}")
print("P_80, any reserve inside [0,1280): 0 exactly (no candidate below 1280)")
