# port of Policy::new / view_count / proof length (mod.rs l.81-196, 293-331, 339-430, 557-572) with PAD_WORDS as a parameter.
# Based on k0/review/policy.py (reviewer's port); binding/fold sample formulas as there.
from math import isqrt
import sys
def clog2(x): return (x-1).bit_length()
TARGET=128; FB=128
def default_johnson(n, rate, slack=8):
    cs=lambda x: isqrt(x)+(isqrt(x)**2!=x)
    root=cs((n*n)<<(2*slack-rate))
    bad=((((1<<slack)-1)*n)-root)>>slack
    lst=-(-(cs(1<<(6*slack+2-rate))-(1<<(2*slack)))//((1<<(2*slack+2-rate))-1))
    return bad,lst
def johnson(positions, rate, slack_log):
    dim=positions>>rate; sq=positions*dim; r=isqrt(sq)
    agr=r+(r*r!=sq)+(-(-positions//(1<<slack_log)))
    ov=dim-1
    lst=positions*(agr-ov)//(agr*agr-positions*ov)
    return positions-agr,lst
def distinct_queries(positions, agreement, req):
    unit=1<<64; man=unit; exp=0
    for i in range(agreement):
        man=-(-(man*(agreement-i))//(positions-i))
        shift=64-(man.bit_length()-1)
        man<<=shift; exp+=shift
        if exp>req or (exp==req and man==unit): return i+1
    return agreement+1
def security(message_log,lanes_log,rate,slack,work=18):
    positions=1<<(message_log-lanes_log+rate)
    dbad,dlist=default_johnson(positions,rate)
    bad,lst=johnson(positions,rate,slack)
    dsb=TARGET+3*(FB+clog2(dlist))+2*clog2(dbad+1)
    fsb=max(dsb, TARGET+3*(FB+clog2(lst))-2*((bad+1).bit_length()-1))
    q=distinct_queries(positions,positions-bad,TARGET+1-work)
    return dict(positions=positions,list=lst,queries=q,fsb=fsb,bad=bad)
def policy(packed_log,data,PAD,rates=(6,8),second=3,slacks=(14,10)):
    pl=max(packed_log,clog2(data+PAD))
    s0=security(pl,4,rates[0],slacks[0]); s1=security(pl-4,second,rates[1],slacks[1])
    fs=lambda s,h: -(-s['fsb']//(FB-h))
    f0=[fs(s0,l) for l in range(pl-1,pl-5,-1)]; f1=[fs(s1,l) for l in range(pl-5,pl-5-second,-1)]
    bs=lambda s,log: -(-(TARGET+2*clog2(s['list']))//(FB-log))
    final=1<<(pl-4-second); lanes=1<<(4+second)
    views=2+sum(2*x+2 for x in f0)+s0['queries']*16+bs(s1,pl-4)+sum(2*x+2 for x in f1)+s1['queries']*((1<<second)-1)+final
    start=(1<<pl)-data; fb=start-start%lanes
    ok=(bs(s0,pl)<=2) and data and (-(-data//lanes) <= PAD-(-(-PAD//lanes))) and views<=PAD and fb>=PAD
    # proof bytes without salts: fields*16 + nonces + root + siblings (range)
    fixed=(views-2)*16+2*(4+second+2)*8+32
    depth0=pl-4+rates[0]; depth1=pl-4-second+rates[1]
    return dict(packed_log=pl,q0=s0['queries'],q1=s1['queries'],rows0=s0['positions'],rows1=s1['positions'],deep=f0+f1,pins=bs(s1,pl-4),final=final,final_lanes=lanes,
                views=views,start=start,first_block=fb,zero_blocks=(fb-PAD)//lanes,mixed_blocks=((1<<pl)-fb)//lanes,accepted=bool(ok),fixed_bytes_unsalted=fixed,
                worst_siblings=(s0['queries']*(depth0-clog2(s0['queries'])+1), s1['queries']*(depth1-clog2(s1['queries'])+1)))
for PAD in (2048,2560,3072,4096):
    for data in (30100,30720,(1<<15)-PAD):
        p=policy(15,data,PAD); print("PAD",PAD,"data",data,p)
