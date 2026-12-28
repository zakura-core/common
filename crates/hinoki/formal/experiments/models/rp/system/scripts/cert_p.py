#!/usr/bin/env python3
# rp-system: own recomputation of the certificate of Theorem P (rs-mixer.md 5.1) for general
# (PAD_WORDS, reserve), 128 final lanes.
#   p_priv = sum over 0 <= i <= PW - rw, 0 <= j <= 8 kmax, 0 <= h <= NMB - ceil(j/8), (i,j,h) != 0,
#            tau = i + j + h - 1, 16 i <= tau <= SP, 2 tau - 16 i <= E = 16 j + 128 h, of
#            C(PW - rw, i) C(8 NMB, j) C(NMB - ceil(j/8), h) C(SP - 16 i, tau - 16 i) min(1, (tau/CAND)^E)
# PW = PAD/16 pad words, rw = reserve/16, SP = PAD - reserve, CAND = SP - SP/128.
# Method: every term in log2 with float64 (lgamma), each term rounded up by 1e-6 bit, log-sum-exp;
# independently the leading terms as exact rationals (fractions) and an exact-rational sum of ALL terms
# with j + h <= JH (i = 0 is forced there when JH < 16), so that the float part only has to show that the
# remainder is far smaller.  If any term has tau > CAND with min(1,.) = 1 the sum is reported as >= 0 bits.
import sys, math
import numpy as np
from fractions import Fraction as Fr
from math import comb, log2
LN2=math.log(2.0)
_LF=np.concatenate(([0.0],np.cumsum(np.log2(np.arange(1,20001,dtype=np.float64)))))  # log2 n!, n <= 20000
def l2c(n,k):
    n=np.asarray(n,dtype=np.int64); k=np.asarray(k,dtype=np.int64)
    n,k=np.broadcast_arrays(n,k)
    bad=(k<0)|(k>n)|(n<0)
    nn=np.where(bad,0,n); kk=np.where(bad,0,k)
    out=_LF[nn]-_LF[kk]-_LF[nn-kk]
    return np.where(bad,-np.inf,out)
def l2fr(x): return log2(x.numerator)-log2(x.denominator)
def cert(PAD,RES,NMB,kmax,verbose=False):
    PW=PAD//16; rw=RES//16; SP=PAD-RES; CAND=SP-SP//128
    if NMB>CAND: return dict(log2=float('inf'),why='lane exhausted: NMB > CAND')
    W=8*NMB
    best=-np.inf; acc=[]  # collect log2 terms chunkwise
    tot=-np.inf; lead=(-np.inf,None)
    jmax=min(8*kmax,W)
    H=np.arange(0,NMB+1,dtype=np.int64)
    for i in range(0,PW-rw+1):
        ci=float(l2c(PW-rw,i))
        if SP-16*i<0: break
        J=np.arange(0,jmax+1,dtype=np.int64)[:,None]
        Hh=H[None,:]
        tau=i+J+Hh-1
        E=16*J+128*Hh
        cj=(J+7)//8
        ok=(Hh<=NMB-cj)&(tau>=16*i)&(tau<=SP)&(2*tau-16*i<=E)&((i+J+Hh)>0)&(tau>=0)
        if not ok.any(): continue
        with np.errstate(divide='ignore',invalid='ignore'):
            lt=ci+l2c(W,J)+l2c(NMB-cj,Hh)+l2c(SP-16*i,tau-16*i)+np.minimum(0.0,E*np.log2(np.maximum(tau,1)/CAND))
            lt=np.where(tau==0,-np.inf,lt)   # tau = 0: (0/CAND)^E = 0 since E >= 16
        lt=np.where(ok,lt+1e-6,-np.inf)
        m=lt.max()
        if m==-np.inf: continue
        s=m+math.log2(float(np.exp2(lt-m).sum())*(1+1e-9))
        tot=np.logaddexp2(tot,s) if tot>-np.inf else s
        if m>lead[0]:
            a=np.unravel_index(np.argmax(lt),lt.shape); lead=(m,(i,int(a[0]),int(a[1])))
    return dict(log2=float(tot),lead=lead,PW=PW,rw=rw,SP=SP,CAND=CAND,W=W)
def exact_small(PAD,RES,NMB,kmax,JH=6):
    PW=PAD//16; rw=RES//16; SP=PAD-RES; CAND=SP-SP//128; W=8*NMB
    tot=Fr(0); terms={}
    for j in range(0,min(8*kmax,W,JH)+1):
        for h in range(0,JH-j+1):
            if h>NMB-(-(-j//8)) or j+h==0: continue
            tau=j+h-1; E=16*j+128*h
            if tau<1 or tau>SP or 2*tau>E: continue
            t=comb(W,j)*comb(NMB-(-(-j//8)),h)*comb(SP,tau)*min(Fr(1),Fr(tau,CAND)**E)
            tot+=t; terms[(0,j,h)]=t
    return tot,terms
if __name__=="__main__":
    pass
