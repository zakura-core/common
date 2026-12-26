from fractions import Fraction as Fr
from math import comb, log2, lgamma, log, exp, factorial
N0,q0,N1,q1=1<<17,37,1<<16,28
def hyp_ge(N,q,m,k):  # P[at least k of m marked among q-subset of N]
    return sum(Fr(comb(m,i)*comb(N-m,q-i),comb(N,q)) for i in range(k,min(m,q)+1))
def L(x): return log2(float(x)) if x>1e-300 else None
def l2(fr):
    n,d=fr.numerator,fr.denominator
    return (n.bit_length()-d.bit_length()) + log2((n/(1<<(n.bit_length()-60)) if n.bit_length()>60 else n)/ (d/(1<<(d.bit_length()-60)) if d.bit_length()>60 else d)) - ((60 if n.bit_length()>60 else n.bit_length()) - (60 if d.bit_length()>60 else d.bit_length()))
def lg(fr):
    from math import log2
    n,d=fr.numerator,fr.denominator
    def big(x):
        b=x.bit_length()
        return (log2(x>>(b-64))+ (b-64)) if b>64 else log2(x)
    return big(n)-big(d)
print("n_un",(N0-q0)+(N1-q1))
nun=(N0-q0)+(N1-q1)
print("TheoremR 2048(1+nun)/(2^128-1): 2^%.3f"%lg(Fr(2048*(1+nun),2**128-1)))
print("2062 variant: 2^%.3f"%lg(Fr(2062*(1+nun),2**128-1)))
print("TheoremA 2^19.8*nun: 2^%.3f"%(19.8+log2(nun)-128), " with 9.07e5: 2^%.3f"%(log2(9.07e5*nun)-128))
print("pairs SZ 2048*pairs: 2^%.3f"%lg(Fr(2048*(comb(N0-q0,2)+comb(N1-q1,2)),2**128-1)), "pairs=2^%.2f"%log2(comb(N0-q0,2)+comb(N1-q1,2)))
T1=hyp_ge(N0,q0,16,1); print("T1 some L0 pos<16: %.4e 2^%.2f"%(float(T1),lg(T1)))
T2=hyp_ge(N1,q1,2,1); print("T2 L1 row 0/1 opened: %.4e 2^%.2f"%(float(T2),lg(T2)))
S0=hyp_ge(N0,q0,8,7)*(1-Fr(q1,N1)); print("class S row0 (>=7 of 8, row0 unopened): %.4e 2^%.2f"%(float(S0),lg(S0)))
S0b=hyp_ge(N0,q0,8,7); print("  without unopened factor 2^%.3f"%lg(S0b))
# row 2 S: row3 opened, row2 unopened, >=7 of [16,32)
p_one=Fr(comb(N1-2,q1-1),comb(N1,q1)) # row3 in, row2 out
S2=p_one*hyp_ge(N0,q0,16,7); print("class S row2 (one mechanism): 2^%.2f; rows 2or3: 2^%.2f"%(lg(S2),lg(2*S2)))
tot=2*S0+2*S2; print("sum of four: %.4e = 2^%.2f"%(float(tot),lg(tot)))
print(">=4 of {0..7}: 2^%.2f"%lg(hyp_ge(N0,q0,8,4)))
both=Fr(comb(N1-2,q1-2),comb(N1,q1)); print("rows 2,3 both opened 2^%.2f; x pos in [16,32): 2^%.2f"%(lg(both),lg(both*hyp_ge(N0,q0,16,1))))
al=Fr(q1,N1)*hyp_ge(N0,q0,8,1); print("alias identity each 2^%.2f, both(union bd) 2^%.2f"%(lg(al),lg(2*al)))
oct7=(N0//8)*hyp_ge(N0,q0,8,7); print("some octet >=7 (union bd) 2^%.2f"%lg(oct7))
oct8=(N0//8)*hyp_ge(N0,q0,8,8); print("some octet full (union bd) 2^%.2f"%lg(oct8))
# four at -95.30: one row of {4..7} unopened, other three opened, 7 of [32,64)
p3=Fr(comb(N1-4,q1-3),comb(N1,q1)); e=p3*hyp_ge(N0,q0,32,7); print("shell2 event each 2^%.2f"%lg(e))
# adjacent pair
print("adjacent pair prob ~ %.4f%%"%(100*comb(37,2)/(N0-1)))
# class B cheapest: 31 of [0,32) + 15 blocks all 128 words into pads<512
pos=Fr(comb(32,31)*comb(N0-32,q0-31),comb(N0,q0)); 
indep=15*128*log2(508/2032)+log2(comb(236,15))
exact_lane=sum(log2((508-i)/(2032-i)) for i in range(15))
print("classB cheapest: positions 2^%.1f ; blocks indep 2^%.1f ; total 2^%.1f ; with within-lane distinctness 2^%.1f"%(lg(pos),indep,lg(pos)+indep,lg(pos)+128*exact_lane+log2(comb(236,15))))
ind127=127*128*log2(127/2032)+log2(comb(236,127)); ex127=128*sum(log2((127-i)/(2032-i)) for i in range(127))+log2(comb(236,127))
print("127 blocks into pad block 0: indep 2^%.0f ; exact distinct 2^%.0f"%(ind127,ex127))
# mod bias
draws=236*128
print("mixer draws",draws," multiplicative bias factor <= (1+2032/2^64)^draws -1 = 2^%.1f ; additive TV bound sum = 2^%.1f"%(log2(draws*2032/2**64),log2(draws*2032/2**64)))
# matching dead words
pA=(984/2032)**16; pB=(985/2032)**16
per_block=6*pA+2*pB
print("dead word prob l'<6: %.4e, l'>=6: %.4e ; per mixed block %.4e"%(pA,pB,per_block))
for nk in (100,108,112): print(" matchmc model nk=%d: expected mixed in K1 %.1f -> rate %.4e"%(nk,nk*236/245,nk*236/245*per_block))
print(" K1 = 92 mixed blocks: %.4e ; 96: %.4e ; note formula 864*(992/2048)^16 = %.4e"%(92*per_block,96*per_block,864*(992/2048)**16))
lam=236*per_block
print("dead blocks among 236: mean %.4f; P[>=k] for k=1..12:"%lam, ["2^%.1f"%log2(sum(exp(-lam)*lam**j/factorial(j) for j in range(k,60))) for k in range(1,13)])
print("PropG (1-600/2032)^376 = e^%.1f"%(376*log(1-600/2032)))
print("C(128,36)=2^%.1f ; *0.11^60 = 2^%.1f ; *0.3^60=2^%.1f"%(log2(comb(128,36)),log2(comb(128,36))+60*log2(0.11),log2(comb(128,36))+60*log2(0.3)))
print("17/17 95%% bound: %.3f"%(1-0.05**(1/17)))
