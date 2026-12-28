import re, sys, statistics as st, collections
R = sys.argv[1]
d = collections.defaultdict(lambda: collections.defaultdict(list)); loads = []
for b in ('2048', '3072', 'p'):
    for l in open(f'{R}/logs/timing_real_{b}.log', errors='replace'):
        m = re.match(r'ROUND \d+ TEST \S+ load (\S+)', l)
        if m: loads.append(float(m.group(1)))
        m = re.search(r'RPTIME (prove|verify) words=(\d+) data=(\d+)(?: frame=\[[^\]]*\])? secs=(\S+) cpu=(\S+)(?: peak_kb=(\d+))?(?: bytes=(\d+))?(?: ok=(\w+))?', l)
        if not m: continue
        kind, words, data, secs, cpu, peak, nbytes, ok = m.groups()
        if kind == 'verify' and ok != 'true': continue
        v = d[(int(words), int(data), b)]
        v[kind + '_s'].append(float(secs)); v[kind + '_cpu'].append(float(cpu))
        if peak: v['peak'].append(int(peak))
        if nbytes: v['bytes'].append(int(nbytes))
print(f"load average at the start of each test process: min {min(loads)} median {st.median(loads)} max {max(loads)}")
mm = lambda x: f"{min(x):.2f}/{st.median(x):.2f}"
print("N data build | proofs | prove wall s min/med | prove cpu s min/med | accepted verifications | verify wall s min/med | verify cpu min/med | proof bytes med (min..max) | process peak MB min/med")
for k in sorted(d, key=lambda k: (k[0], k[1], {'2048': 0, '3072': 1, 'p': 2}[k[2]])):
    v = d[k]
    print(f"{k[0]} {k[1]} {k[2]:>4} | {len(v['prove_s'])} | {mm(v['prove_s'])} | {mm(v['prove_cpu'])} | {len(v['verify_s'])} | {mm(v['verify_s'])} | {mm(v['verify_cpu'])} | {st.median(v['bytes']):.0f} ({min(v['bytes'])}..{max(v['bytes'])}) | {min(v['peak'])/1024:.0f}/{st.median(v['peak'])/1024:.0f}")
