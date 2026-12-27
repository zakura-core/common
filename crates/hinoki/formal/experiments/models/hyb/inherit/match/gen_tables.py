# Certified fixed-point tables of log2(n), scale 2^40, from decimal.Decimal.ln (correctly rounded, 60 digits).
# L2UP[n] >= 2^40 log2 n >= L2DN[n], both integers, L2UP - L2DN <= 1.
from decimal import Decimal, getcontext, ROUND_FLOOR
getcontext().prec = 60
LN2 = Decimal(2).ln()
SC = 1 << 40
NMAX = 30400
up = [0]*(NMAX+1); dn = [0]*(NMAX+1)
for n in range(1, NMAX+1):
    if n & (n-1) == 0:
        up[n] = dn[n] = (n.bit_length()-1)*SC
        continue
    x = Decimal(n).ln()/LN2*SC
    fl = int(x.to_integral_value(rounding=ROUND_FLOOR))
    frac = x - fl
    assert Decimal('1e-30') < frac < 1 - Decimal('1e-30'), n   # Decimal error is below 1e-40 here
    dn[n] = fl; up[n] = fl+1
with open('l2tab.bin','wb') as f:
    import struct
    f.write(struct.pack('<q', NMAX))
    f.write(struct.pack('<%dq' % (NMAX+1), *up))
    f.write(struct.pack('<%dq' % (NMAX+1), *dn))
# spot check against exact integer comparison: 2^(dn/SC) <= n <= 2^(up/SC)  <=>  2^dn <= n^SC ... too big; check a weaker exact fact
# n^(2^10) vs 2^(floor/ceil of dn,up / 2^30)
for n in [3,5,7,985,2032,2033,1888,30208]:
    p = n**1024
    lo = dn[n] >> 30; hi = -((-up[n]) >> 30)
    assert (1 << lo) <= p <= (1 << hi), n
print("tables written; exact spot checks passed")
