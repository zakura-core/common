# Own check of the mixer recorded in a prover dump (HNKX4 header): rule P_80 properties, independent of the C model.
import struct, sys, collections
f = open(sys.argv[1], 'rb'); assert f.read(8)[:5] == b'HNKX4'
u = lambda: struct.unpack('<Q', f.read(8))[0]
logn, ll0, ll1, data, pads, start, fb, fl, p0, p1, nb, lp, nf = [u() for _ in range(13)]
fs = [u() for _ in range(nf)]; nmix = u()
N = 1 << logn; assert nmix == N - fb and fb % fl == 0 and fb >= pads
use = collections.Counter(); per_lane = collections.defaultdict(set); zero_scale = 0; seen = set()
for _ in range(nmix):
    pos, pad = u(), u(); sc = f.read(16)
    assert fb <= pos < N and pos not in seen; seen.add(pos)
    lane = pos % fl
    assert pad % fl != lane, "lane rule"
    assert pad not in per_lane[lane], "injective per lane"
    per_lane[lane].add(pad); use[pad] += 1; zero_scale += sc == bytes(16)
mn, mx = min(use), max(use)
print(f"{sys.argv[1].split('/')[-1]}: N=2^{logn} data={data} pads={pads} final_lanes={fl} first_block={fb} mixed={nmix} | selected pads: min index {mn}, max index {mx}, distinct {len(use)} of {pads-1280} selectable, pads below 1280 selected: {sum(v for p,v in use.items() if p<1280)}, max uses of one pad {max(use.values())}, zero scales {zero_scale} | lane rule ok, per-lane injective ok")
assert mn >= 1280 and zero_scale == 0
