import json,re,os,glob
d=os.path.dirname(os.path.abspath(__file__)); st=json.load(open(d+'/stats.json')); T=open(d+'/notes_template.md').read(); S=open(d+'/summary.txt').read()
def tsv2md(block):
    L=[l for l in block.strip().split('\n')]
    out=['| '+' | '.join(L[0].split('\t'))+' |','|'+'---|'*len(L[0].split('\t'))]
    out+=['| '+' | '.join(l.split('\t'))+' |' for l in L[1:]]
    return '\n'.join(out)
def sect(a,b): return S[S.index(a):S.index(b)].split('\n',1)[1]
R={k:str(v) for k,v in st.items() if isinstance(v,(int,str))}
R['NE345']=str(st['NE3']+st['NE4']+st['NE5'])
R['TOTALS']='\n'.join('    '+l for l in S[:S.index('\nTable 1')].strip().split('\n')).replace('E2 adversarial','all other')
R['TABLE1']=tsv2md(sect('Table 1','\nTable 2')); R['TABLE2']=tsv2md(sect('Table 2','\nTable 3')); R['TABLE3']=tsv2md(sect('Table 3','\nTable 4')); R['TABLE4']=tsv2md(sect('Table 4','\nAnomalies'))
R['E2MISTEXT']=("Off-diagonal entries: %d rows, in %d runs: %s. All of them are the merged-space effect of section 5 "
 "(each of these runs has at least 13 shell-4 points: opened rows in 16..31 plus occupied octets in 16..31; family I reaches this through consecutive runs of rows). In all of them d_x^U equals the Spec prediction (table 1)."%(
 sum(1 for a in open(d+'/summary.txt') if a.startswith('  E2-formula')),len(st['ANOM_E2_RUNS']),', '.join('`%s`'%x.split('/')[1] if x.startswith('E2_adv') else '`%s`'%x for x in st['ANOM_E2_RUNS'])))
R['RQTEXT']=', '.join(x.replace('E2 ','') for x in st['RQ_LT28'])
R['E3TEXT']="%d position sets with several challenge sets (sizes %s); row-by-row identical (x, d_x^U, pred) lists in %d of %d"%(st['E3_groups'],st['E3_sizes'],st['E3_consistent'],st['E3_groups'])
R['E4TEXT']='; '.join("`%s`: %s, %d L0ROW lines"%(t,', '.join(a+' '+b for a,b in l),n) for t,l,n in st['E4']) or 'no run finished'
# GC state
def gclog(c,k,inv):
    f=d+'/gc/theta_c%d_k%d_inv%d.log'%(c,k,inv)
    return open(f).read() if os.path.exists(f) else ''
def done(c,k,inv):
    t=gclog(c,k,inv); m=re.search(r'TOTAL.*',t); return m.group(0) if m else None
t3a,t3b=done(7,3,0),done(7,3,1)
print('theta7 k3:',t3a,'|',t3b); print('theta7 k2:',done(7,2,0),'|',done(7,2,1))
R['_t3a']=str(t3a); R['_t3b']=str(t3b)
json.dump(R,open(d+'/fill_values.json','w'),indent=1)
extra=json.load(open(d+'/fill_manual.json')) if os.path.exists(d+'/fill_manual.json') else {}
R.update(extra)
missing=set(re.findall(r'\{\{(\w+)\}\}',T))-set(R)
print('missing keys:',missing)
for k,v in R.items(): T=T.replace('{{'+k+'}}',v)
os.makedirs('/tmp/claude-0/s/819529963963/scratchpad/notes',exist_ok=True)
open('/tmp/claude-0/s/819529963963/scratchpad/notes/l1-lab.md','w').write(T)
