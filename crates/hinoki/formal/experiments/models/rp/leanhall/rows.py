from fractions import Fraction as Fr
import math
rows=[(3692,29,29),(30916,242,128),(34525,270,128),(51931,406,128),(62280,487,128),(69332,542,96),(100656,787,96),(114581,896,96)]
def lg(fr): return math.log2(fr.numerator)-math.log2(fr.denominator)
for d,NMB,k in rows:
    W=8*NMB
    lead=Fr(W*(W-1)//2*1792,1778**32)
    b=lead+Fr(113*(8*k+1)*(NMB+1),2**400)
    l=-lg(b)
    k1=math.floor(l*10); k3=math.floor(l*1000)
    ok1= b**10<=Fr(1,2**k1); ok3 = b**1000<=Fr(1,2**k3)
    print(d,NMB,k,"lead log2",lg(lead),"bound",-l,"k10",k1,ok1,"k1000",k3,ok3, "int",math.floor(l))
