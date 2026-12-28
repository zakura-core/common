import re, sys, statistics as st, collections
d = collections.defaultdict(lambda: collections.defaultdict(list)); b = None; loads = []
for l in open(sys.argv[1]):
    m = re.match(r'BUILD (\S+) rep (\d+) load (\S+)', l)
    if m: b = m.group(1); loads.append(float(m.group(3))); continue
    m = re.match(r'TIME N=2\^(\d+) data=(\d+) pads=(\d+) trial=\d+ proof=(\d+) mask=(\S+) commit=(\S+) bind=(\S+) prove=(\S+) verify=(\S+)', l)
    if m:
        g = m.groups(); key = (int(g[0]), int(g[1]), b)
        for name, v in zip(('proof', 'mask', 'commit', 'bind', 'prove', 'verify'), g[3:]): d[key][name].append(float(v))
print(f"load average during the run: min {min(loads)} median {st.median(loads)} max {max(loads)}")
print("N data build | samples | proof bytes median (min..max) | mask ms min/med | commit ms min/med | prove ms min/med | verify ms min/med")
for key in sorted(d, key=lambda k: (k[0], k[1], {'2048': 0, '3072': 1, 'p': 2}[k[2]])):
    v = d[key]; f = lambda n: f"{1000*min(v[n]):.2f}/{1000*st.median(v[n]):.2f}"
    print(f"2^{key[0]} {key[1]} {key[2]:>4} | {len(v['proof'])} | {st.median(v['proof']):.0f} ({min(v['proof']):.0f}..{max(v['proof']):.0f}) | {f('mask')} | {f('commit')} | {f('prove')} | {f('verify')}")
