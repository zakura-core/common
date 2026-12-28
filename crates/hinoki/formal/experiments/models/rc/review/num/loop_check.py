# REVIEW: exact-rational test of Lemma LOOP (rc-theorem.md): SD((T,z_T) or CAP) <= min(R, 1/max(p,p')) * delta_F
# and of the keep-secret counterexample shape (PART iii): tilt of a kept secret by a q-dependent check.
from fractions import Fraction as Fr
import random, itertools
random.seed(12345)
def rand_dist(n):
    w=[random.randint(0,6) for _ in range(n)]
    if sum(w)==0: w[0]=1
    s=sum(w); return [Fr(x,s) for x in w]
worst=Fr(0); cases=0
for trial in range(4000):
    n=random.randint(2,6); mu=rand_dist(n); nu=rand_dist(n) if random.random()<0.8 else mu[:]
    G=[random.random()<0.6 for _ in range(n)]
    p=sum(m for m,g in zip(mu,G) if g); pp=sum(m for m,g in zip(nu,G) if g)
    dF=(sum(abs(a-b) for a,b,g in zip(mu,nu,G) if g)+abs(p-pp))/2
    for R in (1,2,3,7):
        # law of (k,z) k<=R, z in G; CAP
        sd=Fr(0)
        for k in range(1,R+1):
            for z in range(n):
                if G[z]: sd+=abs((1-p)**(k-1)*mu[z]-(1-pp)**(k-1)*nu[z])
        sd+=abs((1-p)**R-(1-pp)**R); sd/=2
        mx=max(p,pp); bound = R*dF if mx==0 else min(Fr(R),1/mx)*dF
        assert sd<=bound, (mu,nu,G,R,sd,bound)
        if bound>0: worst=max(worst,sd/bound)
        cases+=1
print("Lemma LOOP: cases",cases,"violations 0, max ratio SD/bound =",float(worst))
# tightness of 1/p: conditioning magnifies
mu=[Fr(1,100),Fr(0),Fr(99,100)]; nu=[Fr(0),Fr(1,100),Fr(99,100)]; G=[True,True,False]
p=Fr(1,100); dF=(abs(mu[0]-nu[0])+abs(mu[1]-nu[1]))/2
R=10**4
sd=sum(abs((1-p)**(k-1)*mu[z]-(1-p)**(k-1)*nu[z]) for k in range(1,R+1) for z in (0,1))/2
print("tightness example: delta_F =",float(dF),"SD(R=1e4) =",float(sd)," ~ delta_F/p =",float(dF/p))
