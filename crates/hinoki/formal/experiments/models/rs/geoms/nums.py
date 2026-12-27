# nums.py: layouts, challenge-degree constants and final bounds for the eight pinned circuits at PAD_WORDS = 3072.
from fractions import Fraction as Fr
from math import log2, comb, exp
import re
PADS=3072
tails={}
cur=None
for line in open('logs/tails.log'):
    m=re.match(r'== (\S+):',line)
    if m: cur=m.group(1); tails[cur]={}; continue
    m=re.match(r'(p_\w+)(?:\[(\d+)\])? .*log2 <= (-?[\d.]+|-inf)',line)
    if m: tails[cur][m.group(1)+(m.group(2) or '')]=float(m.group(3))
circ=[('ks13_3692',13,3692,'key-switch authorization'),('js2_30916',16,30916,'IronwoodJoinSplit<2>'),('orc_34525',16,34525,'OrchardRecovery'),
      ('sap_51931',16,51931,'SaplingRecovery'),('pay_62280',16,62280,'payment, first key'),('k69_69332',17,69332,'IronwoodJoinSplit<5>'),
      ('p100_100656',17,100656,'payment, second key'),('ksv_114581',17,114581,'key-switch validity')]
fam={13:dict(Q0=58,Q1=33,s=[5]*7),16:dict(Q0=38,Q1=28,s=[6,6,6,5,5,5,5]),17:dict(Q0=38,Q1=28,s=[6,6,6,6,6,5,5])}
rho=Fr(1,2**128-1)
def L(x): return log2(float(x)) if x>0 else float('-inf')
print("circuit | N | A | start | first_block | kb | Z | B | NB | n rows | k* | n-k* | nu | nu7 | reserve | nsl | kappa")
for tag,n,A,name in circ:
    f=fam[n]; N=1<<n; NB=N>>7; start=N-A; fb=start-start%128; kb=fb//128; B=NB-kb; Z=kb-24
    s=f['s']; Q0=f['Q0']; Q1=f['Q1']
    rows=2+sum(2*x+2 for x in s)+2+16*Q0+NB+8*Q1; kst=Q1+s[6]+Z+1
    ns1=2+s[0]+s[1]+s[2]+s[3]; nu=Q0+ns1; nu7=nu-s[3]; res=9*nu+7*nu7
    nch=ns1+2+s[4]+s[5]+s[6]; nsl=nch+Q0+Q1; kappa=nsl-24
    degA=(nu-1)*(2+s[0]+4*s[1]+2*s[2]+s[3]); degA7=(nu7-1)*(2+s[0]+4*s[1]+2*s[2])
    sumc=8*2+8*s[0]+32*s[1]+16*s[2]+8*s[3]+8*2+4*s[4]+2*s[5]+s[6]
    print(f"{name} | 2^{n} | {A} | {start} | {fb} | {kb} | {Z} | {B} | {NB} | {rows} | {kst} | {rows-kst} | {nu} | {nu7} | {res} | {nsl} | {min(kappa,B)}")
    mixed=N-fb; dmix=exp(mixed*3048/2**64)-1
    T=tails[tag]
    if n==13:
        rowdeg=2*(N-1)+2*s[0]*(N//2-1)+sum(2*s[f]*(N//2**(f+1)-1+f) for f in range(1,7))+2*(N//16+3)+7*(24+B)+4*8*Q1
        odeg=2*(N-2)+2*(N//2-2+1)+2*(N//4-2+2)+2*(N//8-2+3)+2*(N//16-2+4)+3*(N//32-2+5)
        cT=rowdeg+odeg
        base=13+degA+degA7+44+(rows-1)+13
        print(f"   deg(A)={degA} deg(A7)={degA7}; c_T={cT} (rows {rowdeg} + O_s {odeg}); PropC conditions 44; R+ {rows-1}; PropC 13; no block-level stage (|K_U|={24+B} < nsl={nsl})")
        print(f"   mixer bias 1+2^{log2(dmix):.2f}; p_def[d] d=1..8: "+", ".join(f"{T['p_def%d'%d]:.3f}" for d in range(1,9))+f"; p_rule {T['p_rule']:.1f}")
        for d in range(1,9):
            c=base+cT*(1 if d==1 else 2)
            tot=Fr(c)*rho+Fr.from_float(2.0**T['p_def%d'%d]*(1+dmix))
            print(f"     d={d}: constant {c} (2^{L(Fr(c)*rho):.3f}): eps <= 2^{L(tot):.3f}")
        c=base+cT
        print(f"     mixer rule: constant {c}: eps <= 2^{L(Fr(c)*rho+Fr.from_float(2.0**T['p_rule'])):.3f}")
        continue
    degB7=60*(kb+nsl-25); cE=13+degA+degB7+39+15+18+2
    cU=cE+degA7+(rows-1)+13
    print(f"   deg(A)={degA} deg(B7)={degB7} c_E={cE} deg(A7)={degA7} sum c_i={sumc} R+ {rows-1} PropC 13; unconditional constant {cU}: log2 {L(Fr(cU)*rho):.3f}; mixer bias 1+2^{log2(dmix):.2f}")
    un=Fr(cU)*rho+Fr.from_float(2.0**T['p_fix1']*(1+dmix))
    print(f"   EVERY position set (fixed K_mix): eps <= 2^{L(un):.3f}   [p_fix1 2^{T['p_fix1']:.4f}]")
    for d in range(1,9):
        cC=cU+sumc*(kb+nsl-26+d)
        pm=(2.0**T['p_nul%d'%d]+2.0**T['p_big']+2.0**T['p_IH'])*(1+dmix)
        tot=Fr(cC)*rho+Fr.from_float(pm)
        print(f"     d_pos >= {d}: constant {cC} (2^{L(Fr(cC)*rho):.3f}), p_nul 2^{T['p_nul%d'%d]:.4f}: eps <= 2^{L(tot):.3f}")
    rl=Fr(cU)*rho+Fr.from_float(2.0**T['p_rule'])
    print(f"   mixer rule (reserve never selected), EVERY position set: eps <= 2^{L(rl):.3f}  [p_rule 2^{T['p_rule']:.1f}]")
# exact dominant terms
for tag,W,s in [('js2',1936,966),('ksv',7168,975),('ks13',232,1236)]:
    for d in (1,7):
        print(f"exact dominant term {tag} d={d}: log2 C({W},{d})({s}/3048)^(16*{d}) = {L(Fr(comb(W,d))*Fr(s,3048)**(16*d)):.4f}")
