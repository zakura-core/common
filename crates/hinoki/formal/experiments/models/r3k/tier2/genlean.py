from fractions import Fraction as Fr
from math import floor
from nums import lg
D=2**256
def hyb(Q,d0,J0,J1,q0,q1,nf,ng,ns,pf):
    t=Fr(ns*Q,D)+Fr(Q,D)*(1+Fr(1,2**760))+Fr(d0*Q+(1+ng)*Q+nf*(Q+1),D)+Fr((Q+q1)*J1+J1*(J1-1)//2,D)
    t+= (Fr((Q+q0)*J0,D)+Fr(1,2**849)) if pf else Fr(Q+q0,D)
    return t
def relx(Q,d0,n0,nf,ng,ns,path):
    t=Fr((ns+1)*Q,D)+Fr(Q,D)+Fr(d0*Q+(1+ng)*Q+nf*(Q+1),D)
    t+= Fr(Q+d0*Q+Q+2,D) if path else Fr(n0*Q+(n0-1)*Q+Q+2,D)
    return t
geos=[('n16',18,2**18,262106,131044,38,28),('n17',19,2**19,524250,262116,38,28),('n13',13,2**13,8134,8159,58,33)]
out=[]
for cname,nf,ng in (('stated',2**20,2**12),('meas',2**11,2**9)):
  for g,d0,n0,J0,J1,q0,q1 in geos:
    for e in (64,100,128):
      Q=2**e
      for pf in (False,True):
        h=hyb(Q,d0,J0,J1,q0,q1,nf,ng,6,pf)
        for path in (False,True):
          r=h+relx(Q,d0,n0,nf,ng,6,path)
          bh=floor(-lg(h)); br=floor(-lg(r))
          assert h<Fr(1,2**bh) and r<Fr(1,2**br)
          nm='%s_%s_q%d_%s_%s'%(cname,g,e,'pf' if pf else 'pb','path' if path else 'inh')
          out.append(f'''theorem {nm} :
    {'hashHybPF' if pf else 'hashHybPB'} (2 ^ {e}) {d0} {J0} {J1} {q0} {q1} {nf} {ng} 6 < 1 / 2 ^ {bh} ∧
    {'hashHybPF' if pf else 'hashHybPB'} (2 ^ {e}) {d0} {J0} {J1} {q0} {q1} {nf} {ng} 6
      + {'relExtraPath' if path else 'relExtraInh'} (2 ^ {e}) {d0} {n0} {nf} {ng} 6 < 1 / 2 ^ {br} := by
  constructor <;> norm_num [hashCommon, hashHybPB, hashHybPF, relExtraPath, relExtraInh]
''')
          print(nm,bh,br,'%.2f %.2f'%(lg(h),lg(r)))
open('lean/part3_generated.txt','w').write('\n'.join(out))
