#!/usr/bin/env python3
"""summarize5.py tag...: tables from logs/<tag>.rust.log (harness, real prover) and logs/<tag>.mx.log (C model, matching)."""
import sys, re, collections, statistics
R='/tmp/claude-0/s/819529963963/scratchpad/r3k/run/logs/'
def cnt(xs):
    c=collections.Counter(xs); return ', '.join(f'{k} x{v}' for k,v in sorted(c.items(),key=lambda kv:str(kv[0])))
for tag in sys.argv[1:]:
    try: rust='\n'.join(open(R+t+'.rust.log').read() for t in tag.split('+'))
    except FileNotFoundError: print(f'== {tag}: no log'); continue
    stats=[]
    for line in rust.splitlines():
        if not line.startswith('STAT'): continue
        d=dict(re.findall(r'(\w+)=(\S+)',line.split(' | ')[0]))
        l0=dict(re.findall(r'(\w+)=(\S+)',line.split(' | ')[1])); l1=dict(re.findall(r'(\w+)=(\S+)',line.split(' | ')[2]))
        stats.append((d,l0,l1))
    pol=[l for l in rust.splitlines() if l.startswith('policy:') or l.startswith('level0:')]
    print(f'== {tag}'); [print('   '+p[:330]) for p in pol[:2]]
    hon=[s for s in stats if s[0]['variant']=='honest']
    if hon:
        pb=[int(s[0]['proof']) for s in hon]
        tot=collections.Counter(); tot1=collections.Counter()
        for s in hon:
            for kv in s[1]['hist'].split(','): k,v=kv.split(':'); tot[int(k)]+=int(v)
            for kv in s[2]['hist'].split(','): k,v=kv.split(':'); tot1[int(k)]+=int(v)
        print(f"   HONEST transcripts {len(hon)}: proof bytes min/median/max {min(pb)}/{int(statistics.median(pb))}/{max(pb)}; view rows {cnt(s[0]['view_rows'] for s in hon)}; a=rank(VG): {cnt(s[0]['a'] for s in hon)}; leak {cnt(s[0]['leak'] for s in hon)}")
        print(f"      level 0: unopened rows per transcript {hon[0][1]['unopened']}; d_x histogram over all transcripts {dict(sorted(tot.items()))}; min d_x {min(int(s[1]['min']) for s in hon)}; class S {sum(int(s[1]['S']) for s in hon)}; class B {sum(int(s[1]['B']) for s in hon)}; undetermined {sum(int(s[1]['undet']) for s in hon)}; rows with d_x<14: {sum(int(s[1].get('below14',0)) for s in hon)}")
        print(f"      level 1 (salted in the hybrid; for information): d histogram {dict(sorted(tot1.items()))}; class S {sum(int(s[2]['S']) for s in hon)}; class B {sum(int(s[2]['B']) for s in hon)}")
        print(f"      times (s, medians; machine shared, rough): commit {statistics.median(float(s[0]['commit']) for s in hon):.3f} prove {statistics.median(float(s[0]['prove']) for s in hon):.3f} verify {statistics.median(float(s[0]['verify']) for s in hon):.4f}")
    for s in stats:
        if s[0]['variant']=='honest': continue
        print(f"   FORCED trial {s[0]['trial']} {s[0]['variant']:7s}: proof {s[0]['proof']}B a={s[0]['a']} | L0 d_x hist {s[1]['hist']} min {s[1]['min']} S={s[1]['S']} B={s[1]['B']} below14={s[1].get('below14')} | L1 hist {s[2]['hist']} S={s[2]['S']} B={s[2]['B']}")
    low=[l for l in rust.splitlines() if 'LOW level-0' in l]
    for l in low[:5]: print('   '+l.strip()[:300])
    try: mx='\n'.join(open(R+t+'.mx.log').read() for t in tag.split('+'))
    except FileNotFoundError: print('   (no mx log yet)'); continue
    secs=mx.split('### ')[1:]
    amap={(s[0]['trial'],s[0]['variant']):int(s[0]['a']) for s in stats}
    full=agree=0; ent=0; mis=0; hdr=0; aeq=0; aneq=0; rnc=[]; coef=[]; sl=[]; Omod=[]; k0=[]; coefU=[]; lanes=[]; match=[]; EDok=[]; lam=[]
    for sec in secs:
        name=sec.split('\n')[0]; m=re.search(r'_t(\d+)_(\w+)$',name); key=(m.group(1),m.group(2))
        m=re.search(r'rank\(nc G\)=(\d+)\s+coef mod nc=(\d+)\s+a=rank\(VG\)=(\d+)',sec)
        if m:
            rnc.append((key[1]=='honest',int(m.group(1)))); coef.append(int(m.group(2)))
            if amap.get(key)==int(m.group(3)): aeq+=1
            else: aneq+=1
        if 'HDR-ONLY' in sec: hdr+=1
        m=re.search(r'RESULT (\w+): view-matrix mismatches (\d+), probe-matrix mismatches (\d+)',sec)
        if m:
            full+=1; agree+= m.group(1)=='AGREE'; mis+=int(m.group(2))+int(m.group(3))
            m2=re.search(r'VIEW MATRIX model vs harness: (\d+) x (\d+) entries',sec); ent+=int(m2.group(1))*int(m2.group(2))
            m3=re.search(r'PROBE MATRICES model vs harness: (\d+) level-0 rows x (\d+) lanes, (\d+) level-1 rows x (\d+) lanes, x (\d+) pads',sec); ent+=(int(m3.group(1))*int(m3.group(2))+int(m3.group(3))*int(m3.group(4)))*int(m3.group(5))
        m=re.search(r'SLICES \(A\): rank of the (\d+) slice vectors on the words a<\d+ = (\d+) ; not E_D\(x\) \(rank \d+ with ev_x on a<\d+\) for (\d+) of (\d+)',sec)
        if m: sl.append(f'{m.group(2)} of {m.group(1)}'); EDok.append((int(m.group(3)),int(m.group(4))))
        m=re.search(r'\[L\] L0\+ PAD: rank\(nc G\)=\d+\s+O mod nc=(\d+) \(of (\d+)\)\s+a - rank\(nc G\)=(\d+)',sec)
        if m: Omod.append(f'{key[1]}: O mod nc (pads) {m.group(1)} of {m.group(2)}, a-rank(ncG)={m.group(3)}')
        m=re.search(r'\[L\] L0\+ U: rank_U\(nc\)>=\d+\s+O mod nc=(\d+) \(of (\d+)\)\s+coef mod nc\+O=(\d+)',sec)
        if m: coefU.append(f'O mod nc on U {m.group(1)} of {m.group(2)}')
        for m in re.finditer(r'\[L\] L0\+ U x=(\d+): lanes x mod nc\+O = (\d+)',sec): lam.append(int(m.group(2)))
        for m in re.finditer(r'\[L\] L0\+ PAD x=\d+: .* a\' - that=(-?\d+)',sec): lanes.append(int(m.group(1)))
        m=re.search(r'\[g0z\] L0\+ U: coef mod nc = (\d+) of 14',sec)
        if m: k0.append(f'{key[1]}: {m.group(1)} of 14')
        m=re.search(r'MATCH .*',sec)
        if m: match.append(dict(re.findall(r'(\w+)=(\S+)',m.group(0))) | {'noK': 'NO-K-prime' in m.group(0)})
    print(f"   MODEL (mx.c) vs harness: full dumps {full}, RESULT AGREE {agree}, entries compared {ent:,}, mismatches {mis}; header-only model runs {hdr}; model a == harness a on {aeq} transcripts, != on {aneq}")
    print(f"      rank(nc G): honest {cnt(v for h,v in rnc if h)}; forced {cnt(v for h,v in rnc if not h)}; coef mod nc (pads, actual gamma_0): {cnt(coef)}")
    print(f"      slice space, condition (A): {cnt(sl)}; probe rows outside E_D: {sum(a for a,b in EDok)} of {sum(b for a,b in EDok)}")
    if Omod: print(f"      L0+ objects ({len(Omod)} dumps): {cnt(Omod)}; {cnt(coefU)}; lanes x mod (nc+O) on U: {cnt(lam)}; a'_x - rank((nc+O+lanes x)G): {cnt(lanes)}")
    if k0: print(f"      (K0) with gamma_0 := 0, coef mod nc on U: {cnt(k0)}")
    if match:
        m0=match[0]
        print(f"      MATCHING ({len(match)} mixers): nu={m0['nu']} reserve={m0['reserve']} spendable={m0['spendable']} del={m0['del']} mixed_blocks={m0['mixed_blocks']} K_mix={m0['K_mix']}{' (no K-prime: |K_U| < del; all mixed blocks used)' if m0['noK'] else ''} left={m0['left']}: deficiency {cnt(int(m['deficiency']) for m in match)}; dead words (all mixed words) {cnt(int(m['dead_words_all']) for m in match)}; min free pads of a mixed word {cnt(int(m['min_free_pads_of_a_word']) for m in match)}; max deficiency over 20 random K_mix {cnt(m.get('random_Kmix_deficiency_max','-') for m in match)}")
