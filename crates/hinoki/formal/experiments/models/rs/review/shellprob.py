from fractions import Fraction as Fr
from math import comb, log2
def l2(x):
    x=Fr(x); n,d=x.numerator,x.denominator
    def L(v):
        b=v.bit_length()
        return log2(v) if b<1000 else (b-60)+log2(v>>(b-60))
    return L(n)-L(d)
def sub(N,Q,k): return Fr(comb(N-k,Q-k),comb(N,Q)) if Q>=k else Fr(0)
N0=N1=8192; Q0=58; Q1=33
pshell=sub(N1,Q1,32)
print("shell [32,64) in level-1 set:", l2(pshell))
best=None
for b in range(0,6):
    T=16<<b
    # word (k,l'), lanes lam=16l'+l, l<16; candidates below T in lane lam: T - #{pads<T : pad%128==lam}
    def pword(lp):
        p=Fr(1)
        for l in range(16):
            lam=16*lp+l; c=T-len([x for x in range(lam,T,128)])
            p*=Fr(c,3048)
        return p
    # data-carrying words: blocks 56..63 all lanes' (64 words) ; plus block 35 lanes' 1..7 if b==5
    words=[(k,lp) for k in range(56,64) for lp in range(8)]
    if b==5: words+= [(35,lp) for lp in range(1,8)]
    s1=sum(pword(lp) for (k,lp) in words)
    # Bonferroni lower bound and union upper bound (words in distinct lanes independent; same lane' different block: injective -> pair prob <= product)
    s2=sum(pword(a[1])*pword(c[1]) for i,a in enumerate(words) for c in words[i+1:])
    ppos=sub(N0,Q0,1<<b)
    lo=pshell*ppos*(s1-s2); up=pshell*ppos*s1
    print(f"b={b}: Pr[L0 contains [0,{1<<b})]=2^{l2(ppos):.2f}  Pr_pi[some of {len(words)} words captured] in [2^{l2(s1-s2):.3f}, 2^{l2(s1):.3f}]  joint honest >= 2^{l2(lo):.2f} (<= 2^{l2(up):.2f})")
