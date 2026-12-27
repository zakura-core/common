#!/usr/bin/env python3
"""Summary of the x6 logs: one line per (log, variant class), plus every exceptional line."""
import re, sys, glob, collections
L = '/tmp/claude-0/s/819529963963/scratchpad/cv/geoms/logs/'
files = sorted(glob.glob(L + 'main_*.log') + glob.glob(L + 'q*_*.log') + glob.glob(L + 'margin_*.log'))
tot = collections.Counter()
for f in files:
    stats = []; struct = {}
    for line in open(f):
        if line.startswith('STRUCT'):
            m = re.search(r'trial=(\d+) variant=(\S+): structural identities lane=(\d+) deep=(\d+) zero_block=(\d+) \(total (\d+)\): not in left kernel of VG (\d+); nonzero on a random vector of F\^N \(types 1,2\) (\d+); nonzero on a random message of the message space (\d+); type-3 vectors vanishing on a random vector of F\^N (\d+); rank (\d+); k=(\d+) so k - rank - 1 = (-?\d+)', line)
            struct[(m.group(1), m.group(2))] = [int(x) for x in m.groups()[2:]]
        if line.startswith('STAT'):
            d = dict(kv.split('=', 1) for kv in line.split()[1:] if '=' in kv)
            stats.append(d)
    if not stats:
        continue
    name = f.split('/')[-1]
    print(f"== {name}: {len(stats)} transcripts, N={stats[0]['N']} data={stats[0]['data']} q={stats[0]['q']} view_count={stats[0]['view_count']}")
    groups = collections.OrderedDict()
    for d in stats:
        st = struct.get((d['trial'], d['variant']))
        extra = st[-1] if st else None
        bad_struct = (st[4] + st[5] + st[6] + st[7]) if st else None
        key = ('honest' if d['variant'] == 'honest' else d['variant'], d['n'], d['a'], d['k'], d['rankKV_full'], d['s'], d['sq'], d['LEAK'], d['prop'], d['vals'], extra, bad_struct)
        groups.setdefault(key, []).append(d['trial'])
        tot['transcripts'] += 1
        tot['leak>0'] += int(d['LEAK']) > 0
        tot['honest'] += d['variant'] == 'honest'
        tot['honest with k = structural + 1'] += d['variant'] == 'honest' and extra == 0
        tot['struct violations'] += bad_struct or 0
        tot['prop false'] += d['prop'] != 'true'
        tot['vals false'] += d['vals'] != 'Some(true)'
    for key, trials in groups.items():
        v, n, a, k, rf, s, sq, leak, prop, vals, extra, bs = key
        rf = '-' if rf == '-1' else rf
        print(f"   {v:16s} x{len(trials):<2d} n={n} a={a} k={k} rank(KV on F^N)={rf} s={s} sq={sq} LEAK={leak} prop={prop} vals={vals} k-structural-1={extra} struct_violations={bs}")
    for line in open(f):
        if line.startswith('TWOW'):
            m = re.search(r'variant=(\S+) case=\[(.*?)\] same_claim=(\w+): view entries moved (\d+) of (\d+); .*mismatches (\d+); rank\[VG\|delta\]=(\d+) vs rank VG=(\d+) => difference in pad span: (\w+)', line)
            tail = re.search(r'pads changed (\d+) of \d+; REAL PROVER on \(r\', D\'\): all (\d+) field values identical: (\w+); challenges identical: (\w+); positions identical: (\w+); differing proof bytes per kind \(F fields, W nonces, H digests, S salts\) (.*?) t=', line)
            print(f"   TWOW {m.group(1):8s} [{m.group(2)}] moved {m.group(4)}/{m.group(5)} model-mismatch {m.group(6)} rank[VG|delta]={m.group(7)} (rank VG {m.group(8)}) in-span={m.group(9)}" + (f" | pads changed {tail.group(1)}; identical values={tail.group(3)} chal={tail.group(4)} pos={tail.group(5)}; byte diffs {tail.group(6)}" if tail else " | no adjustment"))
        if line.startswith('MARGIN') or line.lstrip().startswith('MARGIN-EXACT') or 'skipped' in line or line.startswith('EXIT') or 'panicked' in line:
            print('   ' + re.sub(r'rank_trace\(e, pad rank\)=\[.*\]', '', line.strip())[:330])
print('TOTALS', dict(tot))

# fast certificates
ftot = collections.Counter()
for f in sorted(glob.glob(L + 'fast_*.log')):
    rows = []
    for line in open(f):
        if line.startswith('FAST'):
            d = dict(kv.split('=', 1) for kv in line.replace('<=', '=').split()[1:] if '=' in kv)
            rows.append(d)
    if not rows:
        continue
    print(f"== {f.split('/')[-1]}: {len(rows)} transcripts, N={rows[0]['N']} data={rows[0]['data']} view_count={rows[0]['view_count']} n={rows[0]['n']}")
    groups = collections.OrderedDict()
    for d in rows:
        key = (d['variant'], d['structural_rank'], d['struct_violations'], d['a_lower'], d['expected_a'], d['kernel_beyond_structural'], d['dir_pivots'])
        groups.setdefault(key, []).append(d['trial'])
        ftot['transcripts'] += 1
        ftot['honest'] += d['variant'] == 'honest'
        ftot['honest with a = n - k*'] += d['variant'] == 'honest' and d['a_lower'] == d['expected_a']
        ftot['data-direction pivots (leak certificates)'] += int(d['dir_pivots'])
        ftot['struct violations'] += int(d['struct_violations'])
    for key, trials in groups.items():
        v, rs, sv, a, ea, kb, dp = key
        print(f"   {v:12s} x{len(trials):<2d} structural_rank={rs} violations={sv} rank(VG)>={a} n-k*={ea} kernel beyond structural<={kb} data-direction pivots={dp}")
    for line in open(f):
        if line.startswith('EXIT') or 'panicked' in line:
            print('   ' + line.strip())
print('FAST TOTALS', dict(ftot))
