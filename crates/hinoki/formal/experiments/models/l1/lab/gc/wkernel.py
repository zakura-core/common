# exact F_2-linear algebra: for each b in 0..7 the set {(y,P) : W_b(y) = W_{b+3}(8P)}, y < 2^16, P < 2^14.
# W_b is F_2-linear with kernel {p < 2^b} (P1).  Claim (ii) of Lemma P4: for b >= 1 the images of W_b (on rows) and of
# P -> W_{b+3}(8P) (on octets) meet exactly in {0, 1}; so W_b(y) = W_{b+3}(8P) iff (y < 2^b and P < 2^b) or
# (2^b <= y < 2^(b+1) and 2^b <= P < 2^(b+1)).
from gf import *
def rank(vs):
    basis={}  # leading bit -> vector
    r=0
    for v in vs:
        while v:
            l=v.bit_length()-1
            if l in basis: v^=basis[l]
            else: basis[l]=v; r+=1; break
    return r
for b in range(8):
    A=[Wv(b,1<<c) for c in range(b,16)]            # image basis of W_b on rows (kernel = y < 2^b)
    Bv=[Wv(b+3,8<<c) for c in range(b,14)]         # image basis of P -> W_{b+3}(8P) (kernel = P < 2^b)
    ra,rb,ru=rank(A),rank(Bv),rank(A+Bv)
    inter=ra+rb-ru
    # kernel dimension of (y,P) -> W_b(y)+W_{b+3}(8P) on F_2^16 x F_2^14
    kd=30-ru
    assert Wv(b,1<<b)==1 and Wv(b+3,8<<b)==1
    assert all(Wv(b,y)==0 for y in range(1<<b)) and all(Wv(b+3,8*P)==0 for P in range(1<<b))
    print(f"b={b}: dim im W_b = {ra} (expected {16-b}), dim im W_(b+3)(8.) = {rb} (expected {14-b}), dim of intersection = {inter}, kernel dim of the sum map = {kd} (structural value 2b+1 = {2*b+1})")
# b = 0: the extra coincidence
print("b=0 extra: W_0(278) == W_3(16):",Wv(0,278)==Wv(3,16))
# consequence used: for y >= 2^(b+1), W_b(y) is not 0 or 1; brute-force check for b = 5,6,7 over all y
for b in (5,6,7):
    bad=sum(1 for y in range(1<<(b+1),1<<16) if Wv(b,y) in (0,1))
    print(f"b={b}: rows y >= {1<<(b+1)} with W_b(y) in {{0,1}}: {bad}")
