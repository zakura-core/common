import struct,sys
# reviewer: for the real mixer of a dump, is  q -> (pad-functional of the first fold coefficient row c0_0's q-part)  onto (F^P)^* ?
# pad p even: coefficient = sum over ODD data positions pos with pi(pos)=p of s_pos q_pos; pad p odd: sum over EVEN data positions.
for path in sys.argv[1:]:
    b=open(path,'rb').read(); off=8; h=struct.unpack_from('<13Q',b,off); off+=104; nf=h[12]; off+=8*nf
    nm,=struct.unpack_from('<Q',b,off); off+=8; start=h[5]; pads=h[4]
    ok=[0]*pads
    for i in range(nm):
        pos,pad=struct.unpack_from('<QQ',b,off); off+=32
        if pos>=start and (pos&1)!=(pad&1): ok[pad]+=1
    print(path.split('/')[-1],'pads with no data position of opposite parity:',sum(1 for x in ok if x==0),'min',min(ok))
