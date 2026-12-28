import re, sys, statistics as st, collections
for f in sys.argv[1:]:
    d = collections.defaultdict(lambda: collections.defaultdict(list))
    for l in open(f, errors='replace'):
        m = re.search(r'RPTIME (prove|verify|prove-error) words=(\d+) data=(\d+)(?: frame=\[[^\]]*\])? secs=(\S+)(?: cpu=(\S+))?(?: peak_kb=(\d+))?(?: bytes=(\d+))?(?: ok=(\w+))?', l)
        if not m: continue
        kind, words, data, secs, cpu, peak, nbytes, ok = m.groups()
        if kind == 'verify': kind += '-' + ok
        v = d[(int(words), int(data), kind)]
        v['secs'].append(float(secs))
        if cpu: v['cpu'].append(float(cpu))
        if peak: v['peak'].append(int(peak))
        if nbytes: v['bytes'].append(int(nbytes))
    print("==", f.split('/')[-1])
    for k in sorted(d):
        v = d[k]; s = v['secs']
        line = f"  words={k[0]} data={k[1]} {k[2]:12s} n={len(s):3d} secs min/med/max {min(s):.3f}/{st.median(s):.3f}/{max(s):.3f}"
        if v['cpu']: line += f" cpu min/med {min(v['cpu']):.2f}/{st.median(v['cpu']):.2f}"
        if v['bytes']: line += f" bytes med {st.median(v['bytes']):.0f} ({min(v['bytes'])}..{max(v['bytes'])})"
        if v['peak']: line += f" peak_kb max {max(v['peak'])}"
        print(line)
