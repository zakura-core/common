# mccheck.py -- Monte Carlo of the mixer (mc*.log) against the exact expectations of mbexact.py
import json, re, math, glob
ex=json.load(open("mbexact.json"))
for fn in sorted(glob.glob("mc[0-9]*.log")):
    L=open(fn).read().splitlines()
    if len(L)<5: print(fn,"incomplete"); continue
    m=re.match(r"PADS=(\d+) FB=\d+ mixed blocks=\d+ mixed words=\d+ trials=(\d+)",L[0]); P=m.group(1); tr=int(m.group(2))
    i=1
    for name in ("F","F'"):
        dead=[int(x) for x in L[i].split(":")[-1].split()]; hist=[int(x) for x in L[i+1].split(":")[-1].split()]; i+=2
        defl=None
        if i<len(L) and "deficiency" in L[i]: defl=L[i].strip(); i+=1
        d=ex[P+name]["dist"]
        cmp=" ".join("k=%d: %d vs %.1f (z=%+.1f)"%(k,hist[k],d[k]*tr,(hist[k]-d[k]*tr)/math.sqrt(max(d[k]*tr,1e-9))) for k in range(0,5))
        print("%s P=%s reserve %-2s trials %d: trials with >=1 dead word %d (exact E[dead words] x trials = %.2f); words with k spendable pads, observed vs exact expectation: %s%s"%(fn,P,name,tr,sum(dead[1:]),d[0]*tr,cmp,("  | "+defl) if defl else ""))
