from fractions import Fraction as Fr
import math
rho = Fr(1, 2**128-1)
def lg(x): return math.log2(x.numerator)-math.log2(x.denominator)
rows = [("30916",28769,1437,13,Fr(1,2**311)),("34525",27089,1437,13,Fr(1,2**311)),("51931",18929,1437,13,Fr(1,2**311)),("62280",14069,1437,13,Fr(1,2**311)),
        ("69332",41793,1953,13,Fr(1,2**310)),("100656",27093,1953,13,Fr(1,2**310)),("114581",20553,1953,13,Fr(1,2**310)),
        ("3692",140249-1343-13,1343,13,Fr(1,2**319))]
for name,c,k,d,p in rows:
    tot=(c+k+d)*rho+p
    L=lg(tot)
    # threshold: floor to 2 decimals (toward weaker)
    t=math.floor(-L*100)   # tot <= 2^-(t/100)
    ok = tot**100 <= Fr(1,2**t)
    ok2 = tot**100 <= Fr(1,2**(t+1))
    print(name,c+k+d,"log2=%.4f"%L,"thr",t,ok,ok2, (c+k+d+1)**100 <= 2**(12800-t))
