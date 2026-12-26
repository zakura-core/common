import sys, math
sys.path.insert(0,'/tmp/claude-0/s/819529963963/scratchpad/hall/consolidate')
import matchbound as mb
for t in [1,2,3]:
    tot,top,nref=mb.bound(8*236,236,92,t)
    print(t,tot,math.log2(tot),top[:3]); sys.stdout.flush()
