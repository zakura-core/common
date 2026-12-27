import struct,sys
# reviewer: with all seven fold challenges = 1 the final word of block b is m[128b+127]; level-0 row 0 is m[0..16).
# count mixed blocks whose word 128b+127 uses a pad < 16 (then the data word is computable), from the real mixer list of a dump.
for path in sys.argv[1:]:
    b=open(path,'rb').read(); off=8; h=struct.unpack_from('<13Q',b,off); off+=104; nf=h[12]; off+=8*nf
    nm,=struct.unpack_from('<Q',b,off); off+=8
    start,first_block=h[5],h[6]; hits=[]
    for i in range(nm):
        pos,pad=struct.unpack_from('<QQ',b,off); off+=32
        if pos%128==127 and pad<16: hits.append((pos,pad,pos>=start))
    print(path.split('/')[-1],'mixed blocks',nm//128,'blocks with pi(128b+127)<16:',hits)
