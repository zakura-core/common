import re,sys
L=open(sys.argv[1]).read().split('## ')[1:]
for blk in L:
    lines=blk.split('\n'); args=lines[0]
    args=re.sub(r'packed_log=(\d+) rates=\S+ slacks=\S+ query_work=\d+ second_fold_log=3',r'N=2^\1',args)
    m=re.search(r'rows=(\d+) pad-rank=(\d+) kernel-dim=(\d+) leak-dim=(\d+).*extra deficit (-?\d+).*in the clear (\d+)',blk)
    t=re.search(r'd=0 rows=(\d+) S=(\d+) B-or-undetermined=(\d+)',blk)
    if m and t: print(f"{args:98s} rows={m.group(1)} rank={m.group(2)} leak={m.group(4)} deficit={m.group(5)} clearpads={m.group(6)} d0/S/BU={t.group(1)}/{t.group(2)}/{t.group(3)}")
    else: print(args,"NO RESULT", lines[1:3])
