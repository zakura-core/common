# Port of Policy::security (crates/hinoki/src/pcs/beep/mod.rs) in exact integer arithmetic.
from math import isqrt, log2, ceil
from fractions import Fraction
FIELD_BITS=128; TARGET=128; JS=8; BINDING_SAMPLES=2
def ceil_log2(x): return (x-1).bit_length()
def ceil_sqrt(x):
    r=isqrt(x); return r+(r*r!=x)
def default_johnson(n,rate):
    root=ceil_sqrt((n*n)<<(2*JS-rate))
    bad=(((1<<JS)-1)*n-root)>>JS
    num=ceil_sqrt(1<<(6*JS+2-rate))-(1<<(2*JS)); den=(1<<(2*JS+2-rate))-1
    return bad,-(-num//den)
def johnson(n,rate,slack):
    dim=n>>rate; sq=n*dim; agreement=ceil_sqrt(sq)+(-(-n//(1<<slack)))
    overlap=dim-1
    lst=n*(agreement-overlap)//(agreement*agreement-n*overlap)
    return n-agreement,lst
def distinct_queries(positions,agreement,required):
    P=64; unit=1<<P; m=unit; e=0
    for i in range(agreement):
        m=-(-(m*(agreement-i))//(positions-i))
        shift=P-(m.bit_length()-1); m<<=shift; e+=shift
        if e>required or (e==required and m==unit): return i+1
    return agreement+1
def hyper_log2(positions,agreement,q):
    s=0.0
    for i in range(q): s+=log2(agreement-i)-log2(positions-i)
    return s
def security(packed_log,levels,work,slacks,level,log):
    lanes_log,rate=levels[level]
    n=1<<(log-lanes_log+rate)
    dbad,dlist=default_johnson(n,rate)
    bad,lst=johnson(n,rate,slacks[level])
    default_bits=TARGET+3*(FIELD_BITS+ceil_log2(dlist))+2*ceil_log2(dbad+1)
    min_bits=TARGET+3*(FIELD_BITS+ceil_log2(lst))-2*((bad+1).bit_length()-1)
    fsb=max(default_bits,min_bits)
    q=distinct_queries(n,n-bad,TARGET+1-work)
    return dict(positions=n,bad=bad,agreement=n-bad,list=lst,queries=q,
        fold_work=ceil_log2(bad+1+2*lst),batch_work=ceil_log2(lst),fsb=fsb,
        qerr=hyper_log2(n,n-bad,q),rate=rate,lanes_log=lanes_log)
def lsum(xs):
    m=max(xs); return m+log2(sum(2**(x-m) for x in xs))
def report(name,packed_log,levels,work,slacks):
    print(f"== {name}: packed_log={packed_log} levels(lanes_log,rate)={levels} query_work={work} slacks={slacks}")
    log=packed_log; stat=[]; worked=[]
    s0=security(packed_log,levels,work,slacks,0,log)
    bs=-(-(TARGET+2*ceil_log2(s0['list']))//(FIELD_BITS-log))
    e=2*log2(s0['list'])+bs*(log-128)
    print(f"  initial binding samples needed={bs} (code fixes {BINDING_SAMPLES}) err<=2^{e:.1f} [L^2 (2^log/|F|)^s]")
    stat.append(e); worked.append(e)
    e=log2(s0['list'])-128; stat.append(e); worked.append(e-s0['batch_work'])
    print(f"  initial batch: err 2^{e:.1f}, work {s0['batch_work']}")
    for level,(lanes_log,rate) in enumerate(levels):
        s=security(packed_log,levels,work,slacks,level,log)
        print(f"  level {level}: rows={s['positions']} (2^{int(log2(s['positions']))}) agreement={s['agreement']} bad={s['bad']} list={s['list']} queries={s['queries']} qerr=2^{s['qerr']:.2f} fold_work={s['fold_work']} batch_work={s['batch_work']} fold_sample_bits={s['fsb']}")
        for f in range(lanes_log):
            log-=1
            ns=-(-s['fsb']//(FIELD_BITS-log))
            deep=3*(128+log2(s['list']))-2*log2(s['bad']+1)+ns*(log-128)
            fold=log2(s['bad']+1+2*s['list'])-128
            batch=log2(s['list'])-128
            stat+= [deep,fold,batch]; worked+=[deep,fold-s['fold_work'],batch-s['batch_work']]
            print(f"    fold to log {log}: deep samples={ns} deep_err=2^{deep:.1f} fold_err=2^{fold:.2f} batch_err=2^{batch:.2f}")
        if level+1<len(levels):
            s1=security(packed_log,levels,work,slacks,level+1,log)
            bs=-(-(TARGET+2*ceil_log2(s1['list']))//(FIELD_BITS-log))
            e=2*log2(s1['list'])+bs*(log-128); stat.append(e); worked.append(e)
            print(f"    level-{level+1} pins: samples={bs} err<=2^{e:.1f}")
            e=log2(s1['list'])-128; stat.append(e); worked.append(e-s1['batch_work'])
        stat.append(s['qerr']); worked.append(s['qerr']-work)
    print(f"  rounds={len(stat)}; statistical: largest 2^{max(stat):.2f}, sum 2^{lsum(stat):.2f}; counting work: largest 2^{max(worked):.2f}, sum 2^{lsum(worked):.2f}")
    print(f"  final message words = 2^{log}")
report("stand-in (docs/piop.md)",15,[(4,6),(3,8)],18,[14,10])
report("Recovery N=2^16",16,[(4,6),(3,8)],18,[14,10])
report("Recovery N=2^17",17,[(4,6),(3,8)],18,[14,10])
report("key-switch auth N=2^13",13,[(4,4),(3,7)],13,[12,11])
