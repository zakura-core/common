# Port of Policy::security (crates/hinoki/src/pcs/beep/mod.rs:293-430), integer arithmetic.
from math import isqrt, log2
from fractions import Fraction
TARGET=128; FIELD_BITS=128; SLACK=8
def ceil_log2(x): return (x-1).bit_length()
def ceil_sqrt(x):
    r=isqrt(x); return r+(r*r!=x)
def default_johnson(n, rate):
    root=ceil_sqrt((n*n)<<(2*SLACK-rate))
    bad=((((1<<SLACK)-1)*n)-root)>>SLACK
    lst=-(-(ceil_sqrt(1<<(6*SLACK+2-rate))-(1<<(2*SLACK)))//((1<<(2*SLACK+2-rate))-1))
    return bad,lst
def johnson(n, rate, slack_log):
    dim=n>>rate; sq=n*dim; root=isqrt(sq)
    agr=root+(root*root!=sq)+(-(-n//(1<<slack_log)))
    ov=dim-1
    lst=n*(agr-ov)//(agr*agr-n*ov)
    return n-agr,lst
def distinct_queries(n, agr, req):
    P=64; unit=1<<P; m=unit; e=0
    for i in range(agr):
        m=-(-(m*(agr-i))//(n-i))
        shift=P-(m.bit_length()-1)
        m<<=shift; e+=shift
        if e>req or (e==req and m==unit): return i+1
    return agr+1
def independent_queries(n, agr, bits):
    lg=n.bit_length()-1; p=1; q=0
    while True:
        q+=1; p*=agr
        ex=q*lg-bits
        if ex<0: continue
        L=p.bit_length()
        if L<=ex or (L==ex+1 and agr&(agr-1)==0): return q
def security(message_log, lanes_log, rate, level, slack_logs, work):
    n=1<<(message_log-lanes_log+rate)
    dbad,dlist=default_johnson(n,rate)
    bad,lst=(dbad,dlist) if slack_logs is None else johnson(n,rate,slack_logs[level])
    dbits=TARGET+3*(FIELD_BITS+ceil_log2(dlist))+2*ceil_log2(dbad+1)
    if slack_logs is not None:
        minb=TARGET+3*(FIELD_BITS+ceil_log2(lst))-2*((bad+1).bit_length()-1)
        fsb=max(dbits,minb)
        q=distinct_queries(n,n-bad,TARGET+1-work)
    else:
        fsb=dbits
        q=independent_queries(n,n-bad,TARGET-work)+1
    return dict(positions=n,bad=bad,agreement=n-bad,list=lst,queries=q,
                fold_work=ceil_log2(bad+1+2*lst),batch_work=ceil_log2(lst),fold_sample_bits=fsb)
def qerr_distinct(n,agr,q):
    f=Fraction(1)
    for i in range(q): f*=Fraction(agr-i,n-i)
    return log2(f.numerator)-log2(f.denominator)
def show(name, packed_log, rates, work, k2, slack):
    print("==",name,"packed_log",packed_log,"rates",rates,"work",work,"second_fold",k2,"slack",slack)
    log=packed_log
    tot=Fraction(0)
    for level,(ll,r) in enumerate(zip([4,k2],rates)):
        s=security(log,ll,r,level,slack,work)
        e=qerr_distinct(s['positions'],s['agreement'],s['queries']) if slack else s['queries']*(log2(s['agreement'])-log2(s['positions']))
        bs=-(-(TARGET+2*ceil_log2(s['list']))//(FIELD_BITS-log))
        fs=[-(-s['fold_sample_bits']//(FIELD_BITS-(log-1-j))) for j in range(ll)]
        print(" level",level,"lanes",1<<ll,"leaf_bytes",32+16*(1<<ll),s,"query_err_log2 %.3f"%e,"with work %.3f"%(e-work),"binding_samples(log=%d)"%log,bs,"fold_samples",fs,"tree_height",s['positions'].bit_length()-1)
        tot+=Fraction(2)**0  # placeholder
        log-=ll
    print(" final_log",log)
show("Recovery N=2^17",15,[6,8],18,3,[14,10])
show("Recovery N=2^16",14,[6,8],18,3,[14,10])
show("KeySwitch N=2^13",13,[4,7],13,3,[12,11])
show("stand-in test default",15,[6,8],18,3,None)
print("################ REAL PINNED")
show("Recovery N=2^16 words",16,[6,8],18,3,[14,10])
show("Recovery N=2^17 words",17,[6,8],18,3,[14,10])
show("KeySwitchAuth N=2^13 words",13,[4,7],13,3,[12,11])
