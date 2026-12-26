import math,sys
from matchbound import bound
for t in range(1,9):
    tot,top,nref=bound(8*91,236-91,None,t)
    tot2,top2,_=bound(8*236,236,92,t) if t in (1,2,7) else (float('nan'),None,None)
    print("t=%d fixedK1(91 mixed) %.4e log2 %.2f | allK1(<=92) %.4e"%(t,tot,math.log2(tot),tot2)); sys.stdout.flush()
