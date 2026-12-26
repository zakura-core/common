# Degree count for the Schwartz-Zippel event of k0-tri.md (Theorem C).  Rows are functionals on F^U with
# polynomial entries in the challenge variables; a minor's total degree is at most the sum of its row degrees.
import math
ns0=[6,6,5,5]; ns1=[5,5,5]; q0,q1=37,28
def nc_sum(ns0,ns1,q0,q1):
    s=2*(16*2047+15)                                  # header pins  X_i(z^16) z^j
    s+=2*ns0[0]*(8*2047+7)                            # fold-0 DEEP  X_i(z^8) z^j   (rows on m_0: no eq factor)
    for g in (1,2,3): s+=2*ns0[g]*((1<<(14-g))-1+g)   # X_t(z), t<2^(14-g), pulled back by eq_g
    s+=2*(2047+4)                                     # level-1 pins on m_4
    for i,g in enumerate((4,5,6)): s+=2*ns1[i]*((1<<(14-g))-1+g)
    s+=q0*16*0+q1*8*4+256*7                           # opened lanes (level 0 constant, level 1 eq_4), final words eq_7
    return s
S=nc_sum(ns0,ns1,q0,q1)
U=2048+32768-2560
tot=0
for f,t in ((2,5),(3,2),(4,2),(5,2),(6,2)):
    foldrows=(U>>(f+1))*(f+1)
    wdeg=32768+2*f+(1 if f>=4 else 0)                 # deg of entries of w_f (gamma_0 = 0)
    d=S+foldrows+t*(wdeg+f)
    print("block f=%d: nc %d + fold rows %d + %d target rows of degree <= %d : %d"%(f,S,foldrows,t,wdeg+f,d)); tot+=d
print("D <= %d = 2^%.2f ; D/2^128 = 2^%.2f"%(tot,math.log2(tot),math.log2(tot)-128))
# robust to the per-fold split of the 37 DEEP points: every DEEP row has degree <= 16383+6
S2=2*32767+2*37*(16383+6)+2*2051+q1*8*4+256*7
tot2=sum(S2+(U>>(f+1))*(f+1)+t*(32768+3*f+1) for f,t in ((2,5),(3,2),(4,2),(5,2),(6,2)))
print("split-free bound: D <= %d = 2^%.2f"%(tot2,math.log2(tot2)))
# per-fold statement (r = 12): blocks f=1..6 with 2 targets each
tot3=sum(S+(U>>(f+1))*(f+1)+2*(32768+3*f+1) for f in range(1,7)); print("six per-fold minors: D12 <= %d = 2^%.2f"%(tot3,math.log2(tot3)))
