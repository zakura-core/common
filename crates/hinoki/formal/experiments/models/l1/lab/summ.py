# summarise l1lab logs: summary.tsv (one line per run), summary.txt (tables)
import glob,re,os,collections,sys
d=os.path.dirname(os.path.abspath(__file__))
def e2pred(Q0,Q1):
    """E2 formulas (hall-exceptional 4.3) for level-1 rows 0..3 (shells -1,0,1); None for opened rows"""
    nP=collections.Counter(p>>3 for p in Q0); out={}
    for y0 in (0,1):
        if y0 not in Q1: out[y0]=7-min(nP[y0],7)
    m2,m3=min(nP[2],7),min(nP[3],7); o2,o3=2 in Q1,3 in Q1
    if not o2 and not o3: out[2]=out[3]=7-max(0,m2+m3-7)
    elif o3 and not o2: out[2]=7-min(7,nP[2]+nP[3])
    elif o2 and not o3: out[3]=7-min(7,nP[2]+nP[3])
    return out
runs=[]
for f in sorted(glob.glob(d+'/logs/*/*.log')):
    exp=f.split('/')[-2]; tag=os.path.basename(f)[:-4]; t=open(f).read()
    if 'SUMMARY' not in t: continue
    r=dict(exp=exp,tag=tag)
    r['Q0']=list(map(int,re.search(r'^Q0:(.*)$',t,re.M).group(1).split())); r['Q1']=list(map(int,re.search(r'^Q1:(.*)$',t,re.M).group(1).split()))
    m=re.search(r'rank_nc=(\d+) sample_dim=\d+ rank_coef0_mod_nc=(\d+)',t); r['rnc']=int(m.group(1)); r['rc0']=int(m.group(2))
    r['rcv']=list(map(int,re.findall(r'rank_vcoef_mod_nc=(\d+)',t)))
    r['a']=list(map(int,re.findall(r'PADPASS mixer=\d+ functionals=\d+ a=(\d+)',t))); r['selftest']=t.count('selftest=ok')==len(r['a']) and 'FAILED' not in t
    r['opened_nonzero']=sum(int(x) for x in re.findall(r'opened_nonzero=(\d+)',t))
    m=re.search(r'PRED rank c\(y\)\|K \(y in Q1\)=(\d+) rank bbar\(P\)=(\d+)',t); r['rq']=int(m.group(1)); r['rb']=int(m.group(2))
    rows=[]
    for m in re.finditer(r'^ROW (\d+) dnc=(\d+) dU=(\d+) pred=(\d+) inspan=(\d) Kx=(\d) dUV=(\S*) dpad=(\S*)(.*)$',t,re.M):
        rows.append(dict(x=int(m.group(1)),dnc=int(m.group(2)),dU=int(m.group(3)),pred=int(m.group(4)),inspan=int(m.group(5)),Kx=int(m.group(6)),dUV=[int(v) for v in m.group(7).split(',') if v],dpad=[int(v) for v in m.group(8).split(',') if v],flags=m.group(9).strip()))
    r['rows']=rows
    m=re.search(r'^SUMMARY \S+ nonGenericRows=(\d+) KxFail=(\d+) predMismatch=(\d+) hallGap=(\d+) UVdiff=(\d+) padAbove=(\d+) inspan=(\d+) K0=(\d)',t,re.M)
    for i,k in enumerate(['nonGeneric','KxFail','predMismatch','hallGap','UVdiff','padAbove','inspan','K0']): r[k]=int(m.group(i+1))
    assert r['nonGeneric']==len(rows) or r['nonGeneric']>3000
    r['l0']=re.findall(r'^HIST (L0\S+): (.*?) \|',t,re.M); r['l0rows']=len(re.findall(r'^L0ROW',t,re.M))
    runs.append(r)
NAMES={'A':'A alias shells -1,0','B':'B shell 1','S2':'S2 shell 2','S3':'S3 shell 3','S4':'S4 shell 4','S5':'S5 shell 5','S6':'S6 shell 6','S7':'S7 shell 7','O':'O octets','I':'I consecutive runs','J':'J shared between trees','K':'K cosets/subspaces','L':'L dense low-index','X':'X cross-shell via K (new)'}
def fam(r):
    if r['exp']=='E1_random': return 'E1 random'
    if r['exp']!='E2_adv': return r['exp']
    t=r['tag']; k=t[:2] if t[0]=='S' else t[0]
    return 'E2 '+NAMES.get(k,k)
out=open(d+'/summary.tsv','w')
out.write("exp\ttag\tmixers\trank_nc\tK0rank\tdimU_T0\ta(pad)\tb(U)\tocc_octets\trank_bbar\tnonGenericRows\tinspanRows\tKxFail\tpredMismatch\thallGap\tUVdiff\tpadAbove\tclassB\tdU_hist_nongeneric\tminDpad\n")
tab=collections.Counter(); tabpad=collections.Counter(); e2tab=collections.Counter(); famstat=collections.defaultdict(lambda: collections.Counter())
anom=[]; rowsamples=0; padsamples=0; zero_rows=0; zeroS=0; classB=0; totunopened=0
for r in runs:
    nm=len(r['a']); F=fam(r); fs=famstat[F]; fs['runs']+=1; fs['mixers']+=nm
    unopened=65536-len(set(r['Q1'])); totunopened+=unopened
    gen=unopened-len(r['rows']); tab[(7,7)]+=gen; tabpad[(7,7)]+=gen*nm; rowsamples+=unopened; padsamples+=unopened*nm
    e2=e2pred(r['Q0'],r['Q1']); byx={w['x']:w for w in r['rows']}
    for x,pv in e2.items():
        du=byx[x]['dU'] if x in byx else 7; e2tab[(pv,du)]+=1
        if du!=pv: anom.append(f"E2-formula mismatch {r['exp']}/{r['tag']} row {x}: formula {pv} dU {du}")
    cb=0; hist=collections.Counter(); mind=7
    for w in r['rows']:
        tab[(w['pred'],w['dU'])]+=1; hist[w['dU']]+=1
        for s in range(nm):
            tabpad[(w['dU'],w['dpad'][s])]+=1; mind=min(mind,w['dpad'][s])
            if w['dpad'][s]==0:
                zero_rows+=1
                if w['dUV'][s]==0: zeroS+=1
                else: cb+=1; anom.append(f"CLASS B {r['exp']}/{r['tag']} row {w['x']} mixer {s}: dpad 0 dUV {w['dUV'][s]}")
        if w['flags'] or not w['Kx']: anom.append(f"{r['exp']}/{r['tag']} row {w['x']}: dnc={w['dnc']} dU={w['dU']} pred={w['pred']} Kx={w['Kx']} dUV={w['dUV']} dpad={w['dpad']} {w['flags']}")
    classB+=cb
    if r['rc0']!=13: anom.append(f"K0 FAILS {r['exp']}/{r['tag']}: rank {r['rc0']}")
    if not r['selftest']: anom.append(f"SELFTEST FAILED {r['exp']}/{r['tag']}")
    if r['opened_nonzero']: anom.append(f"opened row nonzero on a kernel {r['exp']}/{r['tag']}")
    if any(v!=14 for v in r['rcv']): anom.append(f"rank(vcoef mod nc) != 14 {r['exp']}/{r['tag']}: {r['rcv']}")
    if any(a!=r['rnc']+13 for a in r['a']): anom.append(f"a != rank_nc+13 {r['exp']}/{r['tag']}: a={r['a']} rank_nc={r['rnc']}")
    for k in ('nonGeneric','KxFail','predMismatch','hallGap','UVdiff','padAbove','inspan'): fs[k]+=r[k]
    fs['reducedRuns']+= 1 if any(w['dU']<7 for w in r['rows']) else 0; fs['K0fail']+= r['rc0']!=13; fs['viewdrop']+= r['rnc']!=1113; fs['classB']+=cb
    fs['zero']+=sum(1 for w in r['rows'] if w['dU']==0)
    out.write("\t".join(map(str,[r['exp'],r['tag'],nm,r['rnc'],r['rc0'],r['rnc']+r['rc0'],"/".join(map(str,r['a'])),"/".join(str(r['rnc']+v) for v in r['rcv']),len(set(p>>3 for p in r['Q0'])),r['rb'],r['nonGeneric'],r['inspan'],r['KxFail'],r['predMismatch'],r['hallGap'],r['UVdiff'],r['padAbove'],cb," ".join(f"d{k}:{v}" for k,v in sorted(hist.items())),mind]))+"\n")
out.close()
S=open(d+'/summary.txt','w')
def P(*a):
    print(*a,file=S)
P(f"runs: {len(runs)}  (E1 random: {sum(1 for r in runs if r['exp']=='E1_random')}, E2 adversarial: {sum(1 for r in runs if r['exp']!='E1_random')})")
P(f"(run, pad selection) pairs: {sum(len(r['a']) for r in runs)};  unopened level-1 rows examined on U: {rowsamples};  (row, pad selection) pad-rank samples: {padsamples}")
P(f"K0 failures: {sum(r['rc0']!=13 for r in runs)};  K_x failures (rows): {sum(r['KxFail'] for r in runs)};  self-test failures: {sum(not r['selftest'] for r in runs)}")
P(f"rows with pred != dU: {sum(r['predMismatch'] for r in runs)};  rows with dpad < dU (Hall gap): {sum(r['hallGap'] for r in runs)};  rows with dpad > dU: {sum(r['padAbove'] for r in runs)};  rows with dUV != dU: {sum(r['UVdiff'] for r in runs)}")
P(f"(row, mixer) samples with dpad = 0: {zero_rows}; of these class S (dUV = 0): {zeroS}; class B: {classB}")
P("\nTable 1: predicted 7 - n_Spec (rows) against measured d_x^U (columns); counts of unopened level-1 rows over all runs")
P("pred\\dU\t"+"\t".join(str(c) for c in range(8)))
for p in range(8): P(f"{p}\t"+"\t".join(str(tab[(p,c)]) for c in range(8)))
P("\nTable 2: d_x^U (rows) against pad-rank excess d_x^pad at random scales (columns); counts of (row, pad selection) samples")
P("dU\\dpad\t"+"\t".join(str(c) for c in range(8)))
for p in range(8): P(f"{p}\t"+"\t".join(str(tabpad[(p,c)]) for c in range(8)))
P("\nTable 3: E2 closed formulas for rows 0..3 (rows) against measured d_x^U (columns); counts of (run, unopened row in 0..3)")
P("E2\\dU\t"+"\t".join(str(c) for c in range(8)))
for p in range(8): P(f"{p}\t"+"\t".join(str(e2tab[(p,c)]) for c in range(8)))
P("\nTable 4: per family")
keys=['runs','mixers','reducedRuns','viewdrop','nonGeneric','zero','inspan','K0fail','KxFail','predMismatch','hallGap','UVdiff','padAbove','classB']
P("family\t"+"\t".join(keys))
for F in sorted(famstat): P(F+"\t"+"\t".join(str(famstat[F][k]) for k in keys))
P("\nAnomalies / flagged rows (%d):"%len(anom))
for a in anom: P("  "+a)
P("\nLevel-0 side checks (runs with -lvl0):")
for r in runs:
    if r['l0']: P(f"  {r['exp']}/{r['tag']}: "+" ; ".join(f"{a}: {b}" for a,b in r['l0']))
S.close(); print(open(d+'/summary.txt').read()[:6000])
# ---- extra statistics for the notes
import json
st={}
st['NRUNS']=len(runs); 
for e,k in (('E1_random','NE1'),('E2_adv','NE2'),('E3_challenges','NE3'),('E4_level0','NE4'),('E5_manymix','NE5')): st[k]=sum(1 for r in runs if r['exp']==e)
st['NPAIRS']=sum(len(r['a']) for r in runs); st['NROWS']=rowsamples; st['NPADS']=padsamples
st['HALL']=sum(r['hallGap'] for r in runs); st['PADABOVE']=sum(r['padAbove'] for r in runs); st['PREDMIS']=sum(r['predMismatch'] for r in runs)
st['K0FAIL']=sum(r['rc0']!=13 for r in runs); st['KXFAIL']=sum(r['KxFail'] for r in runs); st['UVDIFF']=sum(r['UVdiff'] for r in runs)
st['NZERO']=zero_rows; st['CLASSB']=classB; st['SELFFAIL']=sum(not r['selftest'] for r in runs); st['OPENBAD']=sum(r['opened_nonzero'] for r in runs)
st['NRED']=sum(v for (a,b),v in tabpad.items() if 1<=a<=6)
st['NREDROWS']=sum(v for (a,b),v in tab.items() if 1<=b<=6); st['NREDRUNS']=sum(1 for r in runs if any(1<=w['dU']<=6 for w in r['rows']))
st['NZEROROWS']=sum(v for (a,b),v in tab.items() if b==0)
st['MINRNC']=min(r['rnc'] for r in runs); st['VIEWDROP']=sum(r['rnc']!=1113 for r in runs)
st['INSPAN7']=sum(1 for r in runs for w in r['rows'] if w['inspan'] and w['pred']==7)
st['INSPANHIGH']=sum(1 for r in runs for w in r['rows'] if w['inspan'] and w['x']>=256)
st['NONGEN_HIGH']=sum(1 for r in runs for w in r['rows'] if w['dU']<7 and w['x']>=256)
st['CAPPED']=[r['tag'] for r in runs if r['nonGeneric']!=len(r['rows'])]
st['RQ_LT28']=sorted(set(fam(r) for r in runs if r['rq']<28))
st['NANOM']=len(anom); st['ANOM_NON_E2']=[a for a in anom if not a.startswith('E2-formula')]
st['ANOM_E2_RUNS']=sorted(set(a.split()[2] for a in anom if a.startswith('E2-formula')))
g=collections.defaultdict(list)
for r in runs:
    if r['exp']=='E3_challenges':
        g[re.sub(r'_c\d+$','',r['tag'])].append(sorted((w['x'],w['dU'],w['pred']) for w in r['rows']))
st['E3_groups']=len(g); st['E3_consistent']=sum(1 for v in g.values() if all(x==v[0] for x in v)); st['E3_sizes']=sorted(len(v) for v in g.values())
st['E5']=[(r['tag'],len(r['a']),r['hallGap'],r['padAbove'],len(r['rows'])) for r in runs if r['exp']=='E5_manymix']
st['E4']=[(r['tag'],r['l0'],r['l0rows']) for r in runs if r['exp']=='E4_level0']
st['FAMS']={F:dict(famstat[F]) for F in famstat}
json.dump(st,open(d+'/stats.json','w'),indent=1)
