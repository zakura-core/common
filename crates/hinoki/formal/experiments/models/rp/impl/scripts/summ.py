import re, glob, sys, collections
R = sys.argv[1]
print("== model against rule-P prover dumps (validate_p.log)")
tag = None
for l in open(R + '/logs/validate_p.log'):
    if l.startswith('##'): tag = l.split()[1:4]
    m = re.search(r'N=2\^(\d+) data=(\d+) q=(\w+) harness rows=(\d+) harness pad-rank=(\d+) mixer_ok=(\d)', l)
    if m: head = m.groups()
    m = re.search(r'\((\d+) x (\d+) entries\): (\d+) mismatches', l)
    if m: val = m.groups()
    m = re.search(r'rank_pads\(V\)=(\d+) rank_pads\(nc\)=(\d+) \| rank_M\(V\)=(\d+) rank_M\(nc\)=(\d+) \| deficit vs n-k\*=(\d+).*identities=(\d+).*combinations\)=(\d+).*LEAK dim \(Lambda mod q\)=(\d+).*CV\(q=(\w+)\): (\w+)', l)
    if m:
        g = m.groups()
        print(f"  2^{head[0]} data {head[1]} q={head[2]} {tag[1]}: entries {val[0]}x{val[1]} mismatches {val[2]} mixer_ok(res=1280)={head[5]} | harness pad rank {head[4]} model rank_pads(V) {g[0]} nc {g[1]} rank_M(V) {g[2]} rank_M(nc) {g[3]} deficit {g[4]} Lambda {g[6]} LEAK {g[7]} CV {g[9]}")
print("== exact q = 0 kernel tests on the rule-P prover (kern_*.log)")
tot = collections.Counter()
for f in sorted(glob.glob(R + '/logs/kern_*.log')):
    rows = collections.Counter(); st = collections.Counter(); ex = None
    for l in open(f):
        if l.startswith('EXIT'): ex = l.strip()
        m = re.search(r'STAT N=2\^(\d+) data=(\d+) pads=(\d+) q=zero seed=(\d+) trial=(\d+) variant=honest proof=\d+ view_count=\d+ n=(\d+) a=(\d+) k=(\d+) rankKV_full=(-?\d+) s=(\d+) sq=(\d+) LEAK=(\d+) prop=(\w+) vals=(\S+)', l)
        if m:
            g = m.groups(); rows[(g[0], g[1], g[5], g[6], g[7], g[8], g[9], g[11], g[12], g[13])] += 1; tot[g[0]] += 1
        m = re.search(r'STRUCT .*\(total (\d+)\): not in left kernel of VG (\d+); nonzero on a random vector of F\^N \(types 1,2\) (\d+); nonzero on a random message of the message space (\d+);.*rank (\d+); k=(\d+) so k - rank - 1 = (-?\d+)', l)
        if m: st[m.groups()] += 1
    for k, c in rows.items():
        print(f"  {f.split('/')[-1]}: {c} transcripts N=2^{k[0]} data={k[1]} n={k[2]} pad rank a={k[3]} k={k[4]} rank(KV on F^N)={k[5]} s=rank(KV iota)={k[6]} LEAK={k[7]} prop={k[8]} vals={k[9]} | {ex}")
    for k, c in st.items():
        print(f"      STRUCT x{c}: identities {k[0]}, not in left kernel {k[1]}, nonzero on F^N (types 1,2) {k[2]}, nonzero on a random message {k[3]}, rank {k[4]}, k={k[5]}, k-rank-1={k[6]}")
print("  transcripts per N:", dict(tot))
