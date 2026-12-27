# Tier-2 numbers of Theorem HYB / REL for the real profiles at 3,072 pads. Exact rationals; logs via Decimal-free log2.
from fractions import Fraction as Fr
from math import comb, log2
import json, sys
from policy import policy, PROFILES
D=2**256
def lg(x):
    x=Fr(x)
    if x==0: return float('-inf')
    n,d=x.numerator,x.denominator
    # exact enough: use bit lengths then float on shifted ratio
    s=n.bit_length()-d.bit_length()
    if s>=0: r=Fr(n, d<<s)
    else: r=Fr(n<<(-s), d)
    return s+log2(float(r))
rho=Fr(1,2**128-1)
EKP=Fr(1,2**(128*16))+sum((k*rho)**(16//k)*Fr(1,2**(128*(k-1))) for k in range(1,17))
def terms(o, Q, n_fin, n_g, n_seed_h, tight_conv=False, pf=False):
    QT=QX=QA=QB=QN=Q
    n0,n1,q0,q1=o['n0'],o['n1'],o['q0'],o['q1']
    d0=n0.bit_length()-1
    J0=n0-q0; J1=n1-q1
    t={}
    t['eps_prg']=Fr(n_seed_h*QX,D)
    t['eps_fs_h']=Fr(QB,D)*(1+Fr(1,2**760))+Fr(d0*QN+(1+n_g)*QT+n_fin*(QX+1),D)
    t['eps_salt1']=Fr((QA+q1)*J1+comb(J1,2),D)
    if pf:
        t['eps_leaf0']=Fr((QB+q0)*J0,D)+comb(n0,2)*EKP
    else:
        t['eps_leaf0']=Fr(QB+q0,D)
    t['eps_prg_s']=Fr((n_seed_h+1)*QX,D)
    t['eps_fs_s']=Fr(QA,D)+Fr(d0*QN+(1+n_g)*QT+n_fin*(QX+1),D)
    if tight_conv: t['eps_conv']=Fr(QA+d0*QN+QT+2,D)
    else: t['eps_conv']=Fr(n0*QA+(n0-1)*QN+QT+2,D)
    hyb=t['eps_prg']+t['eps_fs_h']+t['eps_salt1']+t['eps_leaf0']
    rel=hyb+t['eps_prg_s']+t['eps_fs_s']+t['eps_conv']
    leaf_h=t['eps_salt1']+t['eps_leaf0']
    leaf_s=Fr((Q+q0+q1)*(J0+J1)+comb(J0+J1,2),D)   # both trees salted, one leaf oracle, position-free
    return t,hyb,rel,leaf_h,leaf_s
if __name__=='__main__':
    meas=json.load(open(sys.argv[1])) if len(sys.argv)>1 else {}
    print('E_s[|F|^-rho_xy] (Lemma KP) <= 2^%.3f'%lg(EKP))
    for name,pl,r,w,k,dw,sl in PROFILES:
        pads=2048 if '2048' in name else 3072
        o=policy(pl,r,w,k,dw,sl,pads)
        m=meas.get(name,{})
        print('='*100); print(name,'N=2^%d'%o['packed_log'],'pads',pads,'n0',o['n0'],'q0',o['q0'],'n1',o['n1'],'q1',o['q1'],'measured' if m else 'no measurement')
        n0,n1,q0,q1=o['n0'],o['n1'],o['q0'],o['q1']; J0=n0-q0; J1=n1-q1
        print('  hidden leaves J0=%d J1=%d ; depth0=%d'%(J0,J1,n0.bit_length()-1))
        print('  salted level-1 hop: per query 2^%.4f, constant C(J1,2)/2^256 = 2^%.3f, opened part q1*J1/2^256 = 2^%.2f'%(lg(Fr(J1,D)),lg(Fr(comb(J1,2),D)),lg(Fr(q1*J1,D))))
        print('  level-0 hop position-bound: per query 2^-256 ; position-free: per query 2^%.4f, delta_0 <= C(n0,2)*EKP = 2^%.2f'%(lg(Fr(J0,D)),lg(comb(n0,2)*EKP)))
        print('  salted today (both trees, one oracle): per query 2^%.4f, constant 2^%.3f'%(lg(Fr(J0+J1,D)),lg(Fr(comb(J0+J1,2),D))))
        print('  saving: %d*32 = %d bytes; kept level-1 salts %d*32 = %d bytes'%(q0,q0*32,q1,q1*32))
        cases=[('stated bounds n_fin=2^20, n_g=2^12, n_seed=6',2**20,2**12,6)]
        if m: cases.append(('measured n_fin=%d (+64 slack), n_g=%d, n_seed_h=6'%(m['n_fin'],m['n_g']),m['n_fin']+64,m['n_g'],6))
        for label,nf,ng,ns in cases:
            print('  ['+label+']  eps_coll <= (C(2 n_fin+16,2))/2^256 = 2^%.2f'%lg(Fr(comb(2*nf+16,2),D)))
            for tc in (False,True):
              for pf in (False,True):
                row=[]
                for e in (64,100,128):
                    t,hyb,rel,lh,ls=terms(o,2**e,nf,ng,ns,tc,pf)
                    row.append('Q=2^%d: hashDelta_h 2^%.2f  Delta_rel 2^%.2f  leaf_h 2^%.2f  leaf_s 2^%.2f'%(e,lg(hyb),lg(rel),lg(lh),lg(ls)))
                print('    conv=%s leaf0=%s'%('path' if tc else 'inherited','pos-free' if pf else 'pos-bound'))
                for x in row: print('       '+x)
            t,hyb,rel,lh,ls=terms(o,2**128,nf,ng,ns,True,False)
            print('    terms at Q=2^128 (pos-bound, path conv): '+'  '.join('%s 2^%.2f'%(k2,lg(v)) for k2,v in t.items()))
