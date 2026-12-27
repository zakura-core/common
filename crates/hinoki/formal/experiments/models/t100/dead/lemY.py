# Lemma Y check: Q0 (37 level-0 positions), V = (X_a(alpha_p))_{a<37}; for each a0<37 solve sum_p t_p X_a(alpha_p) = delta_{a,a0} (a<37)
# and test whether u(a) = sum_p t_p X_a(alpha_p) vanishes on all of [37,101).  Predicted: only if shell(a0) is contained in Q0.
from gf import *
import random
def shell(a): 
    if a<2: return [a]
    s=a.bit_length()-1; return list(range(1<<s,2<<s))
def test(Q0,name):
    ev=[bat(7,p) for p in Q0]               # words a<128
    A=[[ev[i][a] for i in range(37)] for a in range(37)]
    bad=[]; viol=0
    for a0 in range(37):
        t=solve(A,[1 if a==a0 else 0 for a in range(37)]); assert t is not None
        u=[0]*128
        for i in range(37):
            if t[i]:
                for a in range(128): u[a]^=mul(t[i],ev[i][a])
        assert all(u[a]==(1 if a==a0 else 0) for a in range(37))
        z=all(u[a]==0 for a in range(37,101))
        z2=all(u[a]==0 for a in range(64,101))
        pred=set(shell(a0))<=set(Q0)
        if z and not pred: viol+=1
        if z: bad.append(a0)
        if z2 and not z: pass
    print("%-34s Bad0=%s  violations of 'Bad0 subset of {a0: shell(a0) in Q0}': %d"%(name,bad,viol),flush=True)
random.seed(5)
def rnd(fixed):
    s=set(fixed)
    while len(s)<37: s.add(random.randrange(1<<17))
    return sorted(s)
test(rnd([]),"uniform")
test(rnd([]),"uniform")
test(rnd(range(0,16)),"0..15 + random")
test(rnd(range(0,8)),"0..7 + random")
test(rnd(range(8,16)),"8..15 + random")
test(rnd(range(4,8)),"4..7 + random")
test(rnd([0,1,2,3,5,9,17,33,40,63]),"low mix")
test(list(range(0,37)),"0..36")
test(list(range(27,64)),"27..63")
test(rnd(range(32,64)),"32..63 + random")
test(rnd(range(16,32)),"16..31 + random")
random.seed(9)
for i in range(6):
    test(sorted(random.sample(range(64),30))+rnd([])[:7],"30 of [0,64) + 7 random")
