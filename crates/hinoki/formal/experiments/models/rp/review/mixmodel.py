# Independent model of Layout::visit under rule P_80 (own code): BLAKE2Xs stream + per-lane partial
# Fisher-Yates over [RES, PADS) minus the lane's own residue class. Compared entry-by-entry
# against files written by the scratch crate (patched with rule_p80.diff).
import hashlib, sys, glob, os
UNK = 0xFFFF << 32

import struct
IV=[0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A,0x510E527F,0x9B05688C,0x1F83D9AB,0x5BE0CD19]
SIG=[[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[14,10,4,8,9,15,13,6,1,12,0,2,11,7,5,3],[11,8,12,0,5,2,15,13,10,14,3,6,7,1,9,4],[7,9,3,1,13,12,11,14,2,6,5,10,4,0,15,8],[9,0,5,7,2,4,10,15,14,1,11,12,6,8,3,13],[2,12,6,10,0,11,8,3,4,13,7,5,15,14,1,9],[12,5,1,15,14,13,4,10,0,7,6,3,9,2,8,11],[13,11,7,14,12,1,3,9,5,0,15,4,8,6,2,10],[6,15,14,9,11,3,0,8,12,2,13,7,1,4,10,5],[10,2,8,4,7,6,1,5,15,11,9,14,3,12,13,0]]
M32=0xffffffff
def b2s_one(msg, digest=32, fanout=1, depth=1, leaf=0, node_offset=0, node_depth=0, inner=0):
    # own BLAKE2s, single block (len(msg) <= 64), unkeyed, no salt/person
    assert len(msg)<=64
    p=struct.pack('<BBBBIIHBB',digest,0,fanout,depth,leaf,node_offset&M32,(node_offset>>32)&0xffff,node_depth,inner)+bytes(16)
    h=[IV[i]^struct.unpack_from('<I',p,4*i)[0] for i in range(8)]
    m=list(struct.unpack('<16I',msg.ljust(64,b'\0')))
    v=h+IV[:]; v[12]^=len(msg); v[14]^=M32
    def G(a,b,c,d,x,y):
        v[a]=(v[a]+v[b]+x)&M32; t=v[d]^v[a]; v[d]=((t>>16)|(t<<16))&M32
        v[c]=(v[c]+v[d])&M32; t=v[b]^v[c]; v[b]=((t>>12)|(t<<20))&M32
        v[a]=(v[a]+v[b]+y)&M32; t=v[d]^v[a]; v[d]=((t>>8)|(t<<24))&M32
        v[c]=(v[c]+v[d])&M32; t=v[b]^v[c]; v[b]=((t>>7)|(t<<25))&M32
    for r in range(10):
        s=SIG[r]
        G(0,4,8,12,m[s[0]],m[s[1]]);G(1,5,9,13,m[s[2]],m[s[3]]);G(2,6,10,14,m[s[4]],m[s[5]]);G(3,7,11,15,m[s[6]],m[s[7]])
        G(0,5,10,15,m[s[8]],m[s[9]]);G(1,6,11,12,m[s[10]],m[s[11]]);G(2,7,8,13,m[s[12]],m[s[13]]);G(3,4,9,14,m[s[14]],m[s[15]])
    return struct.pack('<8I',*[h[i]^v[i]^v[i+8] for i in range(8)])[:digest]
assert b2s_one(b'abc')==hashlib.blake2s(b'abc').digest()
assert b2s_one(b'x'*32,node_offset=UNK|5,leaf=32,inner=32,fanout=3,depth=2)==hashlib.blake2s(b'x'*32,node_offset=UNK|5,leaf_size=32,inner_size=32,fanout=3,depth=2).digest()
def stream(seed):
    h = hashlib.blake2s(person=b"HinokiS1")
    label = b"Halo2 BEEP compact mixer v1"
    h.update(len(label).to_bytes(8,'little')); h.update(label); h.update(seed)
    root = hashlib.blake2s(h.digest(), node_offset=UNK).digest()
    idx = 0
    while True:
        yield b2s_one(root, fanout=0, depth=0, leaf=32, node_offset=UNK|idx, inner=32)
        idx += 1
class Rd:
    def __init__(s, seed): s.g = stream(seed); s.buf = b''
    def read(s, n):
        while len(s.buf) < n: s.buf += next(s.g)
        r, s.buf = s.buf[:n], s.buf[n:]; return r
def visit(active, words, fl, seed, RES=1280, PADS=3072):
    start = words - active; fb = start - start % fl; assert fb >= PADS
    rd = Rd(seed); out = []
    for lane in range(fl):
        av = [p for p in range(RES, PADS) if p % fl != lane]
        for i, pos in enumerate(range(fb + lane, words, fl)):
            rem = len(av) - i; assert rem > 0
            j = i + int.from_bytes(rd.read(8), 'little') % rem
            av[i], av[j] = av[j], av[i]
            while True:
                sc = rd.read(16)
                if sc != bytes(16): break
            out.append((pos, av[i], sc.hex()))
    return out
tot = 0
for fn in sorted(glob.glob(sys.argv[1] + '/v_*.txt')):
    _, active, words, fl, s = os.path.basename(fn)[:-4].split('_')
    L = open(fn).read().split('\n'); seed = bytes.fromhex(L[0])
    got = [(int(a), int(b), c) for a, b, c in (x.split() for x in L[1:] if x)]
    for RES in ((1280, 0) if s=='0' and int(words)==8192 else (1280,)):
        mine = visit(int(active), int(words), int(fl), seed, RES)
        mism = sum(1 for a, b in zip(mine, got) if a != b) + abs(len(mine) - len(got))
        print(f"{os.path.basename(fn)} model RES={RES}: entries {len(got)} mismatches {mism} minpad {min(b for _,b,_ in got)}")
        if RES == 1280: tot += mism
print("TOTAL mismatches vs rule P_80 model:", tot)
