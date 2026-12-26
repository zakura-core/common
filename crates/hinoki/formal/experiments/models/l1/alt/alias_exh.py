# Exhaustive single-point alias check: all octets P < 2^14 against all level-1 rows y < 2^16.
# b(P)[k] = X_{8k}(alpha_{8P}),  c(y)[k] = X_k(alpha_y).  Coordinate k=0 is 1 for both, coordinate k=1 is
# S_3(alpha_{8P})/nrm_3 resp. alpha_y/nrm_0 (nrm_0 = 1). So b(P) proportional to c(y) on K forces
# alpha_y = S_3(alpha_{8P}) (normalised), i.e. that field element must have bit-length <= 16.
from gf import mul, S
import sys
hits=[]
for P in range(1<<14):
    g=S(3,8*P)           # normalised S_3 at alpha_{8P}
    if g < (1<<16):
        y=g
        # compare all coordinates k in K
        ok=True
        for k in list(range(16))+list(range(20,256)):
            cb=1; cc=1
            for b in range(8):
                if (k>>b)&1:
                    cb=mul(cb,S(b+3,8*P)); cc=mul(cc,S(b,y))
            if cb!=cc: ok=False; break
        hits.append((P,y,ok))
print("octets P < 2^14 with S_3(alpha_8P) in the level-1 domain (y < 2^16):",[(P,y) for P,y,ok in hits])
print("of these, b(P) = c(y) on all of K:",[(P,y) for P,y,ok in hits if ok])
