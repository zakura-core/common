# port of Policy::security (mod.rs l.293-331, 339-430, 557-572) for Policy::new(15,[6,8],18,3,30100,Some([14,10]))
from math import isqrt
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
s0=security(15,4,6,14); s1=security(11,3,8,10)
print(s0); print(s1)
fs=lambda s,h: -(-s['fsb']//(FB-h))
f0=[fs(s0,l) for l in (14,13,12,11)]; f1=[fs(s1,l) for l in (10,9,8)]
print("fold samples",f0,f1)
bs=lambda s,log: -(-(TARGET+2*clog2(s['list']))//(FB-log))
print("binding samples level0 (must be <=2):",bs(s0,15)," level-1 pins:",bs(s1,11))
views=2+sum(2*x+2 for x in f0)+s0['queries']*16+bs(s1,11)+sum(2*x+2 for x in f1)+s1['queries']*7+256
print("view_count",views)
