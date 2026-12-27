# summ.py -- summary of rkm/rkb logs: one record per run (a "seed=" header), merged per (seed, PADS, A).
import re, sys, collections
def runs(fn):
    cur=None
    for line in open(fn):
        if line.startswith("seed="):
            if cur is not None: yield cur
            cur=dict(head=line.strip(),lines=[])
        elif cur is not None: cur["lines"].append(line.rstrip())
    if cur is not None: yield cur
for fn in sys.argv[1:]:
    seen=set(); T=collections.Counter(); vals=collections.defaultdict(collections.Counter); nrun=0
    for r in runs(fn):
        h=r["head"]; m=re.match(r"seed=(\d+) PADS=(\d+) q=\S+ gamma0=(\S+) A=(\d+)",h)
        if not r["lines"] or not any(l.startswith(" ROW") for l in r["lines"]): continue   # incomplete
        key=(m.group(1),m.group(3),m.group(4))
        if key in seen: continue
        seen.add(key); nrun+=1; g=m.group(3)
        for l in r["lines"]:
            if l.startswith(" PI:"):
                mm=re.search(r"reserve 992 -> (\d+), reserve 662 -> (\d+) ; least number of spendable pads of a mixed word: (\d+) / (\d+)",l)
                if g=="0": vals["dead992"][mm.group(1)]+=1; vals["dead662"][mm.group(2)]+=1; vals["minspend992"][mm.group(3)]+=1; vals["minspend662"][mm.group(4)]+=1
            elif l.startswith(" PAD"):
                mm=re.search(r"rank\(nc\)=(\d+)  \+coef=(\d+)  rank\(view\)=(\d+)",l); vals["pad rank(view) gamma0="+g][mm.group(3)]+=1
            elif l.startswith(" MSG"):
                mm=re.search(r"rank\(view\)=(\d+)   b-a=(-?\d+)",l); vals["msg rank(view)"][mm.group(1)]+=1; vals["b-a"][mm.group(2)]+=1
            elif l.startswith(" UCOORD"):
                mm=re.search(r"rank_U\(nc\)=(\d+) .* coef mod nc=(\d+)  dim_U\(view\)=(\d+)",l); vals["rank_U(nc)"][mm.group(1)]+=1; vals["coef mod nc"][mm.group(2)]+=1; vals["dim_U T_0"][mm.group(3)]+=1
            elif l.startswith(" D1:"):
                mm=re.search(r"rank on (\d+) nonzero blocks=(\d+); untwisted on the (\d+) pad blocks=(\d+); all on pad blocks=(\d+); on K1 \(first (\d+) nonzero blocks\)=(\d+) \[\(b\) (\w+)\]",l)
                if g=="0": vals["D1 rank all/padblocks(untw)/padblocks/K1"]["%s/%s/%s/%s (%s) K1=%s blocks"%(mm.group(2),mm.group(4),mm.group(5),mm.group(7),mm.group(8),mm.group(6))]+=1
            elif l.startswith(" D:"):
                if g=="0": vals["D"][l.strip()]+=1
            elif l.startswith(" SIGMA"):
                mm=re.search(r"SIGMA(\S*) .*\[rank_U=\d+: (\w+)\]  probes with d_Sigma != d_U: (\d+) of (\d+)",l)
                vals["Theorem F%s column set: rank(view) vs rank_U"%mm.group(1)][mm.group(2)]+=1; vals["Theorem F%s column set: probes d_Sigma != d_U / checked"%mm.group(1)]["bad"]+=int(mm.group(3)); vals["Theorem F%s column set: probes d_Sigma != d_U / checked"%mm.group(1)]["checked"]+=int(mm.group(4))
            elif l.startswith(" ROW"):
                mm=re.match(r" ROW L(\d) x=(\d+): d_pad=(\d+)(?: msg_excess=(\d+) class=(\w))?(?: d_nc=(\d+) d_U=(\d+) \(K_x\)=(\d+))?",l)
                lv=mm.group(1); vals["L%s d_pad gamma0=%s"%(lv,g)][mm.group(3)]+=1
                if mm.group(5): vals["L%s class"%lv][mm.group(5)]+=1; vals["L%s msg_excess - d_pad"%lv][str(int(mm.group(4))-int(mm.group(3)))]+=1
                if mm.group(7): vals["L%s d_U"%lv][mm.group(7)]+=1; vals["L%s d_nc - d_U"%lv][str(int(mm.group(6))-int(mm.group(7)))]+=1; vals["L%s (K_x)"%lv][mm.group(8)]+=1; vals["L%s d_pad(T_0) - d_U"%lv][str(int(mm.group(3))-int(mm.group(7)))]+=1
    seeds=set(k[0] for k in seen)
    print("== %s: %d complete runs, %d transcripts (seeds %s..%s)"%(fn,nrun,len(seeds),min(seeds,key=int) if seeds else "-",max(seeds,key=int) if seeds else "-"))
    for k in sorted(vals): print("   %-62s %s"%(k,dict(vals[k])))
