import re,glob
rows=[]
for f in ['battery1.log','battery2.log','battery3.log','battery4.log','battery5.log','battery6.log','e_mal_pay16_a.log']:
    try: txt=open(f).read()
    except: continue
    if f.startswith('e_mal'):
        txt='## '+txt.replace('# args: mode=r3-inst ','',1)
    for blk in txt.split('## ')[1:]:
        args=blk.split('\n')[0]
        m=re.search(r'rows=(\d+) pad-rank=(\d+) kernel-dim=(\d+) leak-dim=(\d+).*extra deficit (-?\d+).*in the clear (\d+)',blk)
        t=re.search(r'd=0 rows=(\d+) S=(\d+) B-or-undetermined=(\d+)',blk)
        if not (m and t): 
            rows.append(None); continue
        d=dict(a.split('=',1) for a in args.split() if '=' in a)
        rows.append(dict(log=f.replace('.log',''),N=d['packed_log'],dw=int(d['data_words']),seed=d['seed'],q=d.get('q','zero'),
            f0=d.get('fold0','gen'),f1=d.get('fold1','gen'),p0=d.get('pos0','rand'),p1=d.get('pos1','rand'),
            n=m.group(1),rank=m.group(2),leak=int(m.group(4)),deficit=m.group(5),clear=m.group(6),S=t.group(2),BU=t.group(3)))
lost=sum(r is None for r in rows); rows=[r for r in rows if r]
gen=[r for r in rows if r['f0']=='gen' and r['f1']=='gen']
spec=[r for r in rows if not (r['f0']=='gen' and r['f1']=='gen')]
def tab(rs,spec):
    out=[]
    h='| data words (N) | q | '+('folds L0 / L1 | ' if spec else '')+'level-0 positions | level-1 positions | rows | pad rank | deficit | leak | pads in clear | d=0 rows S / B-or-undet. | seed |'
    out.append(h); out.append('|'+'---|'*(h.count('|')-1))
    for r in rs:
        out.append(f"| {r['dw']:,} (2^{r['N']}) | {r['q']} | "+(f"{r['f0']} / {r['f1']} | " if spec else '')+f"{r['p0']} | {r['p1']} | {r['n']} | {r['rank']} | {r['deficit']} | {'**%d**'%r['leak'] if r['leak'] else 0} | {r['clear']} | {r['S']} / {r['BU']} | {r['seed']} |")
    return '\n'.join(out)
g=tab(sorted(gen,key=lambda r:(int(r['N']),r['dw'],r['seed'])),False)
s=tab(sorted(spec,key=lambda r:(int(r['N']),r['dw'],r['seed'])),True)
summ=f"Totals: {len(gen)} instances with generic challenges, leak 0 in {sum(r['leak']==0 for r in gen)} of them; {len(spec)} instances with specialised (Boolean) fold challenges, leak > 0 in {sum(r['leak']>0 for r in spec)}. {lost} runs gave no result line (stopped by me when the batteries were re-planned, or killed by the machine memory limit while other jobs ran; not counted; the Boolean-fold runs at N = 2^17 are among them)."
open('table_generic.md','w').write(g+'\n\n'+summ+'\n'); open('table_spec.md','w').write(s+'\n')
print(summ); print(len(g.split('\n')),len(s.split('\n')))
