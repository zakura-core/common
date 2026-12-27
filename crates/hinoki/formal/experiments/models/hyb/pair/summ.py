import re,glob,collections
tot=collections.Counter(); runs=0; pairs=0; rows=collections.Counter(); rowsU=collections.Counter(); seeds=[]
per=[]
for fn in sorted(glob.glob('bat_*.log')):
    cur=None
    for line in open(fn):
        if line.startswith('###'): cur=line.strip()
        m=re.match(r' HIST cat=(\S+) pr=(\d+) joint=(\d+) uncond=(\d+) prU=(\d+) count=(\d+)',line)
        if m: tot[(fn.split('.')[0].rstrip('123'),m.group(1),int(m.group(2)),int(m.group(3)),int(m.group(4)),int(m.group(5)))]+=int(m.group(6))
        m=re.match(r' ROWHIST d:(.*)laneU:(.*)',line)
        if m:
            for a,b in re.findall(r'(\d+):(\d+)',m.group(1)): rows[(fn.split('.')[0].rstrip('123'),int(a))]+=int(b)
            for a,b in re.findall(r'(\d+):(\d+)',m.group(2)): rowsU[(fn.split('.')[0].rstrip('123'),int(a))]+=int(b)
        m=re.match(r' SUMMARY seed=(\d+) pairs=(\d+) min_pr=(\d+) min_joint=(\d+) min_uncond=(\d+) min_prU=(\d+) a=(\d+)',line)
        if m: runs+=1; pairs+=int(m.group(2)); per.append((fn,cur,)+tuple(int(g) for g in m.groups()))
print("complete runs:",runs,"pairs:",pairs)
for g in ('bat_rand','bat_special','bat_alias'):
    r=[p for p in per if p[0].startswith(g)]
    print(g,": runs",len(r),"pairs",sum(p[3] for p in r),"min pr",min(p[4] for p in r),"min joint",min(p[5] for p in r),"min uncond",min(p[6] for p in r),"min prU",min(p[7] for p in r))
    print("   rows d_x:",sorted((k[1],v) for k,v in rows.items() if k[0]==g)," laneU:",sorted((k[1],v) for k,v in rowsU.items() if k[0]==g))
    cats=collections.defaultdict(collections.Counter)
    for k,v in tot.items():
        if k[0]==g: cats[k[1]][k[2:]]+=v
    for c in cats: print("   %-12s"%c, " ".join("(pr=%d,joint=%d,uncond=%d,prU=%d):%d"%(k+(v,)) for k,v in sorted(cats[c].items())))
print("random seeds:",[p[2] for p in per if p[0].startswith('bat_rand')])
