#!/usr/bin/env python3
# parse logs/<exp>/<tag>.log into summary.tsv and print tables
import re,glob,os,sys,collections
rows=[]
for path in sorted(glob.glob("logs/*/*.log")):
    exp=path.split("/")[1]; tag=os.path.basename(path)[:-4]
    if exp.startswith("E11"): continue
    t=open(path).read()
    if "\nRES " not in t: continue
    d=dict(exp=exp,tag=tag)
    m=re.search(r"RUN tag=\S+ seed=(\d+) ov=(\S+)",t); d["seed"]=m.group(1); d["ov"]=m.group(2)
    m=re.search(r"MAIN cols=(\d+) rank_nc=(\d+) \(of \d+\) rank_coef_mod_nc=(\d+) kappa0=(-?\d+) asc=(\d+) desc=(\d+) pair=(\d+) rank_without_fold\(a=0\)=(\w+) rank_c0s=(\d+) rank_c1s=(\d+)",t)
    d["rank_nc"]=int(m.group(2)); d["rkC"]=int(m.group(3)); d["kappa0"]=int(m.group(4)); d["asc"]=m.group(5); d["desc"]=m.group(6); d["pair"]=m.group(7); d["wo"]=m.group(8)
    m=re.search(r"RES .* Dok=(\d) full=(\d) verify=(\S+) tri=(\d+) cum=(\w+) hi=(\d+)",t)
    d["Dok"]=m.group(1); d["verify"]=m.group(3); d["tri"]=m.group(4); d["cum"]=m.group(5); d["hi"]=m.group(6)
    d["trisum"]=sum(int(c) for c in d["tri"])
    pr=re.findall(r"PROBE level=(\d) row=(\d+) d_nc=(\d+) rank_coef_mod_nc\+x=(\d+) Kx=(\w+) d_T0=(\d+)",t)
    d["probes"]=pr
    d["nx0"]=sum(1 for p in pr if p[0]=="0"); d["nx1"]=sum(1 for p in pr if p[0]=="1")
    d["kx0fail"]=[(p[1],p[2],p[3],p[5]) for p in pr if p[0]=="0" and int(p[3])!=d["rkC"]]
    d["kx1fail"]=[(p[1],p[2],p[3],p[5]) for p in pr if p[0]=="1" and int(p[3])!=d["rkC"]]
    d["red0"]=[(p[1],p[2],p[5]) for p in pr if p[0]=="0" and (p[2]!="16" or p[5]!="16")]
    d["red1"]=[(p[1],p[2],p[5]) for p in pr if p[0]=="1" and (p[2]!="7" or p[5]!="7")]
    rows.append(d)
with open("summary.tsv","w") as f:
    f.write("exp\ttag\tseed\tov\trank_nc\trank_coef_mod_nc\tkappa0\tasc\tdesc\tpair\ttri\ttrisum\tcum\thi\tDok\tverify\tnx0\tnx1\tKx_drop_level0\tKx_drop_level1\treduced_level0(row,d_nc,d_T0)\treduced_level1\n")
    for d in rows:
        f.write("\t".join(str(d[k]) for k in ["exp","tag","seed","ov","rank_nc","rkC","kappa0","asc","desc","pair","tri","trisum","cum","hi","Dok","verify","nx0","nx1","kx0fail","kx1fail","red0","red1"])+"\n")
print("runs parsed:",len(rows))
by=collections.defaultdict(list)
for d in rows: by[d["exp"]].append(d)
print("| experiment | runs | kappa0 = 0 | kappa0 > 0 | kappa0 < 0 | tri patterns | probes L0 / L1 | K_x drops L0 / L1 | verify ok | D prefix ok |")
print("|---|---|---|---|---|---|---|---|---|---|")
for e in sorted(by):
    r=by[e]; tp=collections.Counter(d["tri"] for d in r)
    print(f"| {e} | {len(r)} | {sum(d['kappa0']==0 for d in r)} | {sum(d['kappa0']>0 for d in r)} | {sum(d['kappa0']<0 for d in r)} | {dict(tp)} | {sum(d['nx0'] for d in r)} / {sum(d['nx1'] for d in r)} | {sum(len(d['kx0fail']) for d in r)} / {sum(len(d['kx1fail']) for d in r)} | {sum(d['verify']=='ok' for d in r)} | {sum(d['Dok']=='1' for d in r)} |")
if len(sys.argv)>1:
    print("\nruns with kappa0 != 0 or tri != 0222222 or K_x drop or rank_nc != 1113:")
    for d in rows:
        if d["kappa0"]!=0 or d["tri"]!="0222222" or d["kx0fail"] or d["kx1fail"] or (sys.argv[1]=="all" and d["rank_nc"]!=1113):
            print(f" {d['exp']} {d['tag']} ov={d['ov']} rank_nc={d['rank_nc']} rkC={d['rkC']} kappa0={d['kappa0']} asc={d['asc']} desc={d['desc']} pair={d['pair']} tri={d['tri']} cum={d['cum']} hi={d['hi']} kx0drop={d['kx0fail']} kx1drop={d['kx1fail']} verify={d['verify']} Dok={d['Dok']}")
