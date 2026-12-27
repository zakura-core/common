# Exact arithmetic for hyb-thm.md (Fractions; matching tails read from the lvl0 logs as floats).
from fractions import Fraction as Fr
from math import log2, comb
import re
def l2(x): return log2(float(x)) if x>0 else float('-inf')
def l2big(num,den): # log2 of num/den for big ints
    from math import log2 as L
    return (num.bit_length()-1+L(num/(1<<(num.bit_length()-1)))) - (den.bit_length()-1+L(den/(1<<(den.bit_length()-1))))
D=2**256; Q128=2**128
n0=2**17; n1=2**16; q0=37; q1=28; h0=n0-q0; h1=n1-q1
print("level 0: leaves %d opened %d hidden %d ; level 1: leaves %d opened %d hidden %d"%(n0,q0,h0,n1,q1,h1))
print("== proof size =="); 
fixed_s=1134*16+18*8+32+65*32; fixed_h=1134*16+18*8+32+28*32
print("fixed part salted %d, hybrid %d, delta %d = 37*32"%(fixed_s,fixed_h,fixed_s-fixed_h))
print("range salted %d..%d ; hybrid %d..%d"%(fixed_s+27*32,fixed_s+746*32,fixed_h+27*32,fixed_h+746*32))
print("leaf input bytes: level 0 salted 32+256=%d (%d blocks), bound tag 32+256=%d (%d blocks), 8-byte index prefix %d (%d blocks), position-free %d (%d blocks)"%(288,-(-288//64),288,-(-288//64),264,-(-264//64),256,256//64))
print("== salted hop, level 1 (Lemma S) ==")
print("per H_A query: hidden1/2^256 = 2^%.4f"%l2big(h1,D))
c1=comb(h1,2); print("collision constant C(%d,2)/2^256 = 2^%.3f"%(h1,l2big(c1,D)))
print("28 opened evaluations: 28*%d/2^256 = 2^%.3f"%(h1,l2big(28*h1,D)))
print("== level-0 hop ==")
print("position-bound: per query 2^-256 ; 37 opened evaluations 37/2^256 = 2^%.3f"%l2big(37,D))
print("position-free : per query %d/2^256 = 2^%.4f ; pair constant C(%d,2)/2^256 = 2^%.3f ; hidden-vs-opened included in the query count"%(h0,l2big(h0,D),h0,l2big(comb(h0,2),D)))
print("== conversion (relative theorem) ==")
print("per H_A query 2^17/2^256 = 2^-239 ; per H_N query (2^17-1)/2^256 = 2^%.4f ; per H query 1/2^256"%l2big(n0-1,D))
print("== tier 1 ==")
def tails(fn):
    d={0:Fr(1)}
    for line in open(fn):
        m=re.match(r"P=\d+ t=\s*(\d+)\s+bound=([0-9.e+-]+)",line)
        if m: d[int(m.group(1))]=Fr(float(m.group(2)))
    return d
base="/home/user/common/crates/hinoki/formal/experiments/models/t100/lvl0/"
degED=6*4*61+5*2*61
coll=Fr(13*2**17,Q128)+Fr(comb(13,2),Q128)
PED=Fr(degED*h0,Q128)+coll
PEDp=Fr(degED*comb(h0,2),Q128)+coll
print("E_D rows 2^%.3f ; E_D pairs: per pair %d/2^128, %d pairs: 2^%.3f"%(l2(PED),degED,comb(h0,2),l2(PEDp)))
k=1150+13+16
def Qj(j,n): return Fr(n*comb(k+13,j),(Q128-1)**j)
bias=1+Fr(1,2**37)
for P,kmax in ((2048,109),(2560,105)):
    p=tails(base+"mbp_%d.log"%P)
    def pt(t):
        if t<=0: return Fr(1)
        if t in p: return p[t]
        return p[max(u for u in p if u<=t)]
    ch=Fr(60*119+kmax*60+39+15+18+14+2,Q128-1)
    row=sum(pt(14-j)*Qj(j,h0) for j in range(1,15)) + PED*pt(11)+sum(pt(11-j)*Qj(j,h0) for j in range(1,12))
    pair=sum(pt(14-j)*Qj(j,comb(h0,2)) for j in range(1,15)) + PEDp*pt(11)+sum(pt(11-j)*Qj(j,comb(h0,2)) for j in range(1,12))
    e0=ch+bias*(pt(14)+row); e0p=ch+bias*(pt(14)+pair); both=ch+bias*(pt(14)+row+pair)
    print("P=%d: c_P/2^128 2^%.3f p_14 2^%.2f | E_0 (rows, L0+) <= 2^%.3f | pairs alone <= 2^%.3f | E_0 u pair event <= 2^%.3f (second-order: rows 2^%.2f pairs 2^%.2f)"%(P,l2(ch),l2(pt(14)),l2(e0),l2(e0p),l2(both),l2(row),l2(pair)))
print("eps_coll <= 2^-217 (2^20 pre-BEEP squeezes), 2^-240.7 (BEEP only)  [inherited, t100-indep]")
print("== totals of the hash terms for sample query budgets (position-bound level 0; n_seed=6, n_fin=2^20, n_g=64) ==")
nseed=6; nfin=2**20; ng=64
for lq in (64,80,100,128):
    Qq=2**lq
    prg=Fr(nseed*Qq,D)
    fs=Fr(Qq,D)*(1+Fr(1,2**760))+Fr(17*Qq+(1+ng)*Qq+nfin*Qq,D)
    salt=Fr((Qq+28)*h1+c1,D)
    leaf=Fr(Qq+37,D)
    leafpf=Fr((Qq+37)*h0+comb(h0,2),D)
    tot=prg+fs+salt+leaf
    # relative
    prgs=Fr((nseed+1)*Qq,D); fss=Fr(Qq,D)+Fr(17*Qq+(1+ng)*Qq+nfin*Qq,D); conv=Fr(n0*Qq+(n0-1)*Qq+Qq+2,D)
    rel=tot+prgs+fss+conv
    # salted reference: both trees salted
    sref=Fr((Qq+65)*(n0+n1-65)+comb(n0+n1-65,2),D)
    print("Q=2^%d each: prg 2^%.2f fs 2^%.2f salt1 2^%.2f leaf0(pb) 2^%.2f leaf0(pf) 2^%.2f | Delta_hash(abs, pb) 2^%.2f | Delta_rel 2^%.2f | salted protocol's own leaf term 2^%.2f"%(lq,l2(prg),l2(fs),l2(salt),l2(leaf),l2(leafpf),l2(tot),l2(rel),l2(sref)))
