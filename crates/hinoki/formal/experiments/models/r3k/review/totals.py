# Reviewer's totals: bound = c_P*rho + (1+2^-34) * sum_{j=0..th} p_{th-j} Q_j ; p_t from match.py / ksmatch.py logs (+0.01 bit margin)
from fractions import Fraction as Fr
from math import comb, log2
import re
rho=Fr(1,2**128-1)
def l2(fr):
    n,d=fr.numerator,fr.denominator; sn=max(0,n.bit_length()-300); sd=max(0,d.bit_length()-300)
    return log2((n>>sn)/(d>>sd))+sn-sd
def up(x):  # rational upper bound of 2^x
    from math import ceil
    k=ceil((x+0.01)*1024); return Fr(2)**(k//1024)*Fr(int(2**((k%1024)/1024)*2**60)+2,2**60)
P={}
for fn in ["match16.log","match17a.log","match17b.log"]:
    for line in open(fn):
        a=line.split(); key=tuple(map(int,a[:4])); P[key]={int(m.group(1)):float(m.group(2)) for m in re.finditer(r"p(\d+)=(-[\d.]+)",line)}
P[(3072,1024,242,84)]={1:-14.3725,2:-29.8356,3:-45.8736,4:-62.3229,5:-79.0928,6:-96.1251,7:-113.3799,8:-130.8275,9:-148.4454,10:-166.2157,11:-184.1242}
def total(cP,rows,k,pt,th):
    s=Fr(0)
    for j in range(0,th+1):
        p=Fr(1) if th-j==0 else up(pt[th-j])
        Q=Fr(1) if j==0 else min(Fr(1),rows*comb(k,j)*rho**j)
        s+=p*Q
    m=(1+Fr(1,2**34))*s
    return l2(cP*rho), l2(m), l2(cP*rho+m)
print("circuit data N kb c_P  log2(c_P rho)  log2(matching part)  log2(bound)")
for name,data,N,nmb in [("JS2 recovery",30916,16,242),("OrchardRecovery",34525,16,270),("SaplingRecovery",51931,16,406),("payment A",62280,16,487),
                        ("JS5 recovery",69332,17,542),("payment B",100656,17,787),("key-switch validity",114581,17,896)]:
    words=1<<N; start=words-data; fb=start-start%128; kb=fb//128; assert (words-fb)//128==nmb and fb>=3072
    if N==16: nu=63; degA=62*(32+48+24+12+5); cap=84; rows=2**18-38; view_nc=1438-14
    else:     nu=64; degA=63*(32+48+24+12+6); cap=86; rows=2**19-38; view_nc=1954-14
    kmax=kb+cap-1; assert kmax<(words//128)
    cP=13+degA+60*kmax+39+15+18+2
    k=view_nc+13+16+13
    r=total(cP,rows,k,P[(3072,1024,nmb,cap)],11)
    print(name,data,"2^%d"%N,kb,cP,"%.3f %.2f %.3f"%r)
ks={1:-11.7654,2:-24.9271,3:-38.6345,4:-52.7442,5:-67.1725,6:-81.8646,7:-96.7820,8:-111.8961,9:-127.1848}
cK=7+79*107+18+9
print("key-switch authorization 3692 2^13 c_K",cK,"%.3f %.2f %.3f"%total(cK,8192,1422,ks,9))
