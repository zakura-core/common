#!/usr/bin/env python3
# randomized structured position families (word-level certificate): prints every instance that is NOT certified
import random, subprocess, sys
random.seed(int(sys.argv[1])); n=int(sys.argv[2]); seed0=int(sys.argv[3])
def p0():
    r=random.random()
    if r<0.45: d=random.randint(5,10); c=random.choice([58,58,57,56,55,52,48,40,30]); c=min(c,2**d if d<6 else 58); return f"sub:{d}:{c}"
    if r<0.6: return f"lo:{random.choice([8,16,32,48,58])}"
    if r<0.75: j=random.randint(1,8); return f"mul:{j}:{random.choice([58,40,20])}"
    if r<0.9: b=random.randint(3,9); return f"rng:{2**b}:{random.choice([58,32,16,8])}"
    return "aff:%d:58"%random.randint(6,9)
def p1():
    r=random.random()
    if r<0.3: b=random.randint(0,5); return f"rng:{2**b}:{2**b}" + random.choice(["",",lo:1",",rng:1:1"])
    if r<0.45: j=random.randint(1,6); return f"mul:{j}:{random.choice([33,24,16,8])}"
    if r<0.65: d=random.randint(4,9); return f"sub:{d}:{min(random.choice([33,24,16,8]),2**d)}"
    if r<0.8: return f"lo:{random.choice([2,4,8,12,16,20,24,28,32])}"
    if r<0.9: b=random.randint(3,5); return f"rng:{2**b}:{2**b-random.randint(1,3)}"
    return "aff:%d:33"%random.randint(6,8)
tot=0; fails=0
for i in range(n):
    a,b=p0(),p1(); s=seed0+i
    out=subprocess.run(["./ks13d","mode=word",f"seed={s}",f"pos0={a}",f"pos1={b}"],capture_output=True,text=True).stdout
    line=[l for l in out.splitlines() if l.startswith("WORD")][0]
    tot+=1
    if "FAILS" in line: fails+=1; print("FAIL",line[:230],flush=True)
print(f"STRUCT-SEARCH instances={tot} not-certified={fails}",flush=True)
