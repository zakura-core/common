# Exact layout arithmetic of rule P_80 (own code; mirrors Layout::visit and Policy::new).
PAD, RES = 3072, 1280
def cand(fl, lane, lo=RES): return sum(1 for p in range(lo, PAD) if p % fl != lane)
for fl in (128, 256):
    cs = {cand(fl, l) for l in range(fl)}; cs0 = {cand(fl, l, 0) for l in range(fl)}
    sel = PAD - RES
    print(f"final_lanes={fl}: candidates per lane rule P {sorted(cs)} (formula {sel - -(-sel//fl)}), stock {sorted(cs0)}")
print("eight pinned circuits (final_lanes 128):")
for name, logn, data in [("ks-auth",13,3692),("JS2",16,30916),("OrchRec",16,34525),("SapRec",16,51931),("pay1",16,62280),("JS5",17,69332),("pay2",17,100656),("ksv",17,114581)]:
    N = 1 << logn; start = N - data; fb = start - start % 128; B = (N - fb)//128
    assert B == -(-data//128)
    print(f"  {name:8s} N=2^{logn} data={data:6d} start={start} first_block={fb} (>= {PAD}: {fb>=PAD}) mixed blocks/lane B={B} <= 1778: {B<=1778}; margin {1778-B}; mixed words {8*B} ; fraction of a lane's candidates used {B/1778:.3f} (stock {B/3048:.3f})")
print("largest data accepted by the lane guard, per (packed_log, final_lanes), and whether it is below the size limit 2^packed_log - 3072:")
for logn in range(12, 19):
    for fl in (128, 256):
        N = 1 << logn; cap = N - PAD
        lim_p = 1778*128 if fl == 128 else 1785*256
        lim_s = 3048*128 if fl == 128 else 3060*256
        print(f"  packed_log={logn} fl={fl}: size limit {cap}; rule P lane limit {lim_p} -> binding: {lim_p < cap}; stock-3072 lane limit {lim_s} -> binding: {lim_s < cap}")
# 2048 repo build
print("repo (2048 pads): lane limit fl=128:", (2048-16)*128, " size limit at 2^18:", (1<<18)-2048)
