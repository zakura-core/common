# Independent port of Policy::new / Policy::security / view_count (crates/hinoki/src/pcs/beep/mod.rs)
# written from the source text; compared with the real code's output in policy3072.log.
from math import isqrt
TARGET=128; FIELD_BITS=128; JOHNSON_SLACK_LOG=8; FIRST_FOLD_LOG=4; BINDING_SAMPLES=2
def ceil_log2(x): return (x-1).bit_length()
def default_johnson(positions, rate):
    cs=lambda x: isqrt(x)+(isqrt(x)**2!=x)
    s=JOHNSON_SLACK_LOG; n=positions
    root=cs((n*n)<<(2*s-rate))
    bad=((((1<<s)-1)*n)-root)>>s
    num=cs(1<<(6*s+2-rate))-(1<<(2*s)); den=(1<<(2*s+2-rate))-1
    return bad, -(-num//den)
def johnson(positions, rate, slack_log):
    dim=positions>>rate; sq=positions*dim; r=isqrt(sq)
    agreement=r+(r*r!=sq)+(-(-positions//(1<<slack_log)))
    overlap=dim-1
    lst=positions*(agreement-overlap)//(agreement*agreement-positions*overlap)
    return positions-agreement, lst
def distinct_queries(positions, agreement, required):
    P=64; unit=1<<P; man=unit; exp=0
    for i in range(agreement):
        man=-(-(man*(agreement-i))//(positions-i))
        shift=P-(man.bit_length()-1)
        man<<=shift; exp+=shift
        if exp>required or (exp==required and man==unit): return i+1
    return agreement+1
class Sec: pass
def security(positions, rate, slack, work):
    dbad,dlist=default_johnson(positions, rate)
    bad,lst=johnson(positions, rate, slack)
    default_bits=TARGET+3*(FIELD_BITS+ceil_log2(dlist))+2*ceil_log2(dbad+1)
    minimum=TARGET+3*(FIELD_BITS+ceil_log2(lst))-2*((bad+1).bit_length()-1)
    s=Sec(); s.positions=positions; s.list=lst
    s.fold_sample_bits=max(default_bits, minimum)
    s.queries=distinct_queries(positions, positions-bad, TARGET+1-work)
    s.fold_work=ceil_log2(bad+1+2*lst); s.batch_work=ceil_log2(lst)
    s.fold_samples=lambda half_log: -(-s.fold_sample_bits//(FIELD_BITS-half_log))
    s.binding_samples=lambda log: -(-(TARGET+2*ceil_log2(s.list))//(FIELD_BITS-log))
    return s
def policy(packed_log, rates, work, second_fold_log, data_words, slacks, PAD_WORDS):
    packed_log=max(packed_log, ceil_log2(data_words+PAD_WORDS))
    assert 10<=packed_log<=18
    lanes_log=[FIRST_FOLD_LOG, second_fold_log]
    out=dict(packed_log=packed_log, N=1<<packed_log, data_words=data_words, pads=PAD_WORDS, work=work)
    log=packed_log; views=BINDING_SAMPLES; fs=[]; secs=[]; grinds=[]
    grinds.append(('batch',None))
    for lvl in range(2):
        positions=1<<(log-lanes_log[lvl]+rates[lvl])
        s=security(positions, rates[lvl], slacks[lvl], work); secs.append(s)
        if lvl==0:
            assert s.binding_samples(packed_log)<=BINDING_SAMPLES
            grinds[0]=('batch', s.batch_work)
        for _ in range(lanes_log[lvl]):
            log-=1; f=s.fold_samples(log); fs.append(f); views+=2*f+2
            grinds += [('fold',s.fold_work),('batch',s.batch_work)]
        final=(lvl==1)
        views+=s.queries*((1<<lanes_log[lvl])-(1 if final else 0))
        if final: views+=1<<log; final_log=log
        else:
            positions1=1<<(log-lanes_log[1]+rates[1])
            s1=security(positions1, rates[1], slacks[1], work)
            pins=s1.binding_samples(log); views+=pins
            grinds.append(('query',work)); grinds.append(('batch',s1.batch_work))
        if final: grinds.append(('query',work))
    final_lanes=1<<(packed_log-final_log)
    assert data_words+PAD_WORDS<=1<<packed_log
    hidden=PAD_WORDS-(-(-PAD_WORDS//final_lanes))
    assert -(-data_words//final_lanes)<=hidden and views<=PAD_WORDS
    start=(1<<packed_log)-data_words; first_block=start-start%final_lanes
    assert first_block>=PAD_WORDS
    out.update(n0=secs[0].positions, n1=secs[1].positions, q0=secs[0].queries, q1=secs[1].queries,
      list0=secs[0].list, list1=secs[1].list, fold_samples=fs, pins1=pins, view_count=views,
      final_words=1<<final_log, final_lanes=final_lanes, grinds=grinds, first_block=first_block,
      mixed_blocks=((1<<packed_log)-first_block)//final_lanes, lanes=[16, 1<<second_fold_log])
    # inventories
    f=fs; q0=out['q0']; q1=out['q1']
    out['V_rows']=2+2*sum(f[:4])+2*len(f)+pins+16*q0+2*sum(f[4:])+out['final_words']+out['lanes'][1]*q1
    assert out['V_rows']==views+q1
    out['field_challenges']=2+3+sum(2*x+2 for x in f)+pins+(1+pins+q0)
    # finalisations of the BEEP layer when no position draw repeats:
    # opening: 1 grind + 3 ; per fold f + grind + x + grind + (f+1) ; pins ; query grind + q0 ; batch grind + (1+pins+q0) ; query grind + q1
    out['beep_squeezes']=3+sum(2*x+2 for x in f)+pins+q0+(1+pins+q0)+q1
    out['beep_grinds']=len(grinds)
    out['beep_fin']=out['beep_squeezes']+out['beep_grinds']+2+1   # + binding transcript (2) + mixer digest (1)
    return out
PROFILES=[
 ('IronwoodJoinSplit<2> (pinned Recovery)',15,[6,8],18,3,30916,[14,10]),
 ('OrchardRecovery',16,[6,8],18,3,34525,[14,10]),
 ('SaplingRecovery',16,[6,8],18,3,51931,[14,10]),
 ('payment, first key',16,[6,8],18,3,62280,[14,10]),
 ('IronwoodJoinSplit<5>',17,[6,8],18,3,69332,[14,10]),
 ('payment, second key',17,[6,8],18,3,100656,[14,10]),
 ('key-switch validity',17,[6,8],18,3,114581,[14,10]),
 ('key-switch authorization',13,[4,7],13,3,3692,[12,11]),
 ('unit-test stand-in @2048',15,[6,8],18,3,30100,[14,10]),
]
if __name__=='__main__':
    for name,pl,r,w,k,dw,sl in PROFILES:
        pads=2048 if '2048' in name else 3072
        o=policy(pl,r,w,k,dw,sl,pads)
        print(name); 
        for key in ['N','data_words','pads','n0','q0','n1','q1','list0','list1','fold_samples','pins1','view_count','V_rows','final_words','final_lanes','first_block','mixed_blocks','field_challenges','beep_squeezes','beep_grinds','beep_fin']:
            print('   ',key,o[key])
        print('    grinds',o['grinds'])
