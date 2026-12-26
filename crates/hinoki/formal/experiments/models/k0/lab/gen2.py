#!/usr/bin/env python3
import random
random.seed(777)
J=[]
def L(xs): return ",".join(str(x) for x in xs)
# E6: brute force on all 32,256 U coordinates (no Theorem-F reduction); seeds 1001..1010 repeat E1 transcripts
for s in range(1001,1011): J.append(f"E6_bruteU rnd{s} -tag rnd{s} -seed {s} -bruteU -full")
J.append("E6_bruteU low_both_s2005 -tag low_both_s2005 -seed 2005 -p0 0-36 -p1 0-27 -x0 37,39,40,224 -x1 28,29,31,32 -bruteU -full")
J.append("E6_bruteU xall_1_s3015 -tag xall_1_s3015 -seed 3015 -ov x*=1 -bruteU -full")
J.append("E6_bruteU shell2_sat_s2025 -tag shell2_sat_s2025 -seed 2025 -p0 32-38,40-46 -p1 4,5 -x0 39,47,48 -x1 6,7 -bruteU -full")
J.append("E6_bruteU hg_all_0 -tag hg_all_0 -seed 8 -ov hg*=0 -bruteU -full")
# E7: dense low random position sets
s=7000
for (B0,B1,reps) in [(40,29,3),(48,32,4),(64,32,4),(64,64,3),(128,64,3),(256,32,2),(256,256,2),(2048,256,3),(131072,29,2),(40,65536,2),(512,128,2)]:
    for r in range(reps):
        s+=1
        P0=random.sample(range(B0),37); P1=random.sample(range(B1),28)
        u0=[x for x in range(min(B0,2048)) if x not in P0]; u1=[x for x in range(min(B1,512)) if x not in P1]
        random.shuffle(u0); random.shuffle(u1)
        x0=sorted(u0[:6]); x1=sorted(u1[:8])
        a=f"-seed {s} -p0 {L(sorted(P0))} -p1 {L(sorted(P1))}"
        if x0: a+=f" -x0 {L(x0)}"
        if x1: a+=f" -x1 {L(x1)}"
        J.append(f"E7_dense_low dense_{B0}_{B1}_s{s} -tag dense_{B0}_{B1}_s{s} {a} -full")
open("jobs2.txt","w").write("\n".join(J)+"\n"); print(len(J))
