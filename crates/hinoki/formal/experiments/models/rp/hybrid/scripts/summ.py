# rp-hybrid: summary of the harness STAT lines and of the own rank checker logs
import re, glob, os, collections
H = '/tmp/claude-0/s/819529963963/scratchpad/rp/hybrid'
print("== harness (crate's prover under rule P_80; all unopened rows by 17 kernel samples)")
for f in sorted(glob.glob(H + '/logs/run/*.rust.log')):
    tag = os.path.basename(f)[:-9]
    hon = collections.Counter(); rows0 = 0; forced = []; seen = set()
    for line in open(f):
        if not line.startswith('STAT'): continue
        kk = re.search(r'seed=(\d+) trial=(\d+) variant=(\S+) proof=(\d+)', line).groups() + (line.split('|', 1)[1],)
        if kk in seen: continue      # a transcript that was run twice (restarted queue) with the same seed, trial, variant, proof size and rank histograms is counted once
        seen.add(kk)
        m = re.search(r'variant=(\S+) .* a=(\d+) leak=(\d+).*L0 unopened=(\d+) min=(\d+) hist=(\S+) S=(\d+) B=(\d+).*L1 unopened=(\d+) min=(\d+) hist=(\S+) S=(\d+) B=(\d+)', line)
        v, a, leak, u0, m0, h0, s0, b0, u1, m1, h1, s1, b1 = m.groups()
        if v == 'honest':
            hon[(a, leak, m0, h0.split(':')[0] if ',' not in h0 else h0, s0, b0, m1, s1, b1)] += 1; rows0 += int(u0)
        else: forced.append((v, a, leak, m0, h0, s0, b0, m1, h1, s1, b1))
    print(f"{tag}: honest transcripts {sum(hon.values())}, unopened level-0 rows scanned {rows0}")
    for k, n in hon.items(): print(f"    x{n}: a={k[0]} leak={k[1]} L0 min d={k[2]} (hist {k[3]}) S={k[4]} B={k[5]} | L1 min d={k[6]} S={k[7]} B={k[8]}")
    for x in forced: print(f"    forced {x[0]:14s}: a={x[1]} leak={x[2]} L0 min d={x[3]} hist {x[4]} S={x[5]} B={x[6]} | L1 min d={x[7]} hist {x[8]} S={x[9]} B={x[10]}")
print("== own rank checker rk.c on the dumps")
agg = collections.defaultdict(lambda: collections.Counter())
for f in sorted(glob.glob(H + '/logs/rk/*.log')):
    t = open(f).read(); tag = os.path.basename(f).split('_x5_')[0]; kind = 'honest' if 'honest' in f else 'forced'
    key = (tag, kind); c = agg[key]
    if 'DONE' not in t: c['INCOMPLETE'] += 1; continue
    c['dumps'] += 1
    c['rule ok'] += 'RULE OK' in t; c['rule violated'] += 'RULE VIOLATED' in t
    c['rank equal harness'] += ': EQUAL' in t; c['rank differs'] += 'DIFFERENT' in t
    for m in re.finditer(r'G matching \((KS graph|K_mix = first|K_mix = last)[^\n]*left=(\d+)[^\n]*dead words=(\d+) matching=\d+ deficiency=(\d+)', t):
        if (m.group(1) == 'KS graph') != ('13' in tag): continue   # the all-words graph is the proof's graph at N = 2^13 only
        c['proof graphs'] += 1; c['deficient proof graphs'] += int(m.group(4)) > 0; c['dead words'] += int(m.group(3)); c['max left'] = max(c.get('max left', 0), int(m.group(2)))
    m = re.search(r'P level 0: probes(?: checked)?=(\d+)(?: of \d+)? min d=(\d+) hist(.*?) \| d<=2: (\d+) \| differs from harness: (\d+) \| private-column structure violations: (\d+)', t)
    c['L0 probes'] += int(m.group(1)); c['L0 d<=2'] += int(m.group(4)); c['L0 differs from harness'] += int(m.group(5)); c['private-column violations'] += int(m.group(6))
    c['L0 min d'] = min(c.get('L0 min d', 99), int(m.group(2)))
    for d, n in re.findall(r'(\d+):(\d+)', m.group(3)): c[f'L0 d={d}'] += int(n)
    m = re.search(r'P level 1: probes(?: checked)?=(\d+)(?: of \d+)? min d=(\d+) hist(.*?) \| d<=2: (\d+) \| differs from harness: (\d+)', t)
    c['L1 probes'] += int(m.group(1)); c['L1 differs from harness'] += int(m.group(5)); c['L1 min d'] = min(c.get('L1 min d', 99), int(m.group(2)))
    m = re.search(r'max cluster=(\d+)', t); c['max cluster'] = max(c.get('max cluster', 0), int(m.group(1)))
    m = re.search(r'min pad=(\d+)', t); c['min pad'] = min(c.get('min pad', 9999), int(m.group(1)))
    m = re.search(r'pivots in private columns: (\d+)', t); c['max private pivots'] = max(c.get('max private pivots', 0), int(m.group(1)))
for key in sorted(agg): print(key, dict(agg[key]))
