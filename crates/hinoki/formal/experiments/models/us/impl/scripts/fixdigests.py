import re,sys,glob
log=open(sys.argv[1]).read(); root=sys.argv[2]
pairs=[]
for m in re.finditer(r'  left: (.*)\n right: (.*)\n',log):
    l,r=m.group(1),m.group(2)
    lh=re.findall(r'[0-9a-f]{64}',l); rh=re.findall(r'[0-9a-f]{64}',r)
    if lh and len(lh)==len(rh):
        pairs+= [(b,a) for a,b in zip(lh,rh) if a!=b]
    elif l.startswith('[') and ',' in l:
        ln=[int(x) for x in re.findall(r'\d+',l)]; rn=[int(x) for x in re.findall(r'\d+',r)]
        pairs.append(('ARR',rn,ln))
files=glob.glob(root+'/**/*.rs',recursive=True)
n=0
for f in files:
    s=open(f).read(); o=s
    for p in pairs:
        if p[0]=='ARR':
            pat=r',\s*'.join(str(x) for x in p[1])
            mm=re.search(pat,s)
            if mm:
                new=', '.join(str(x) for x in p[2]); s=s[:mm.start()]+new+s[mm.end():]; n+=1
        else:
            if p[0] in s: s=s.replace(p[0],p[1]); n+=1
    if s!=o: open(f,'w').write(s); print('edited',f)
print('pairs',len(pairs),'replacements',n)
