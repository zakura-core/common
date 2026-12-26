# Independent check (written from src/pcs/beep/mod.rs and commitment.rs, not from the C model) of the exact
# identities used in the proof, on a random m in F^N, N = 2^15.  All identities hold on F^N (no kernel needed).
import random
MOD=(1<<128)|0x87
def mul(a,b):
    r=0
    while b:
        if b&1: r^=a
        b>>=1; a<<=1
        if a>>128: a^=MOD
    return r
def inv(a):
    r=1; s=a
    for _ in range(127): s=mul(s,s); r=mul(r,s)
    return r
nrm=[]
for i in range(15):                      # NovelBasis::new (commitment.rs l.272-286)
    v=1<<i
    for n in nrm: v=mul(v,v^n)
    nrm.append(v)
nin=[inv(v) for v in nrm]
def at(log,pt):                          # NovelBasis::scaled_at (l.292-304)
    o=[1]; v=pt
    for i in range(log):
        n=mul(v,nin[i]); o+= [mul(t,n) for t in o]; v=mul(v,v^nrm[i])
    return o
def interleaved(log,lanes_log,z):        # interleaved_evaluation_weights (mod.rs l.499-528)
    lp=z
    for _ in range(lanes_log): lp=mul(lp,lp)
    outer=at(log-lanes_log,lp); pw=[1]
    for _ in range((1<<lanes_log)-1): pw.append(mul(pw[-1],z))
    return [mul(o,p) for o in outer for p in pw]
def dot(a,b):
    s=0
    for x,y in zip(a,b):
        if x and y: s^=mul(x,y)
    return s
def bind(v,x): return [v[2*i]^mul(x,v[2*i]^v[2*i+1]) for i in range(len(v)//2)]   # bind_low / interpolate
def coef(m,w):                           # the two fold-coefficient fields (mod.rs l.846-852)
    c0=0;c1=0
    for i in range(len(m)//2):
        c0^=mul(m[2*i],w[2*i]); c1^=mul(m[2*i]^m[2*i+1],w[2*i]^w[2*i+1])
    return c0,c1
rnd=random.Random(7); R=lambda: rnd.getrandbits(128)|1
N=1<<15; m0=[rnd.getrandbits(128) for _ in range(N)]
zeta=[R(),R()]; g=[R(),R()]; z=R(); gs=R(); x0,x1,x2=R(),R(),R(); gam0,gam1=R(),R()
ok=True
def chk(name,a,b):
    global ok; print(("ok   " if a==b else "FAIL ")+name); ok&= (a==b)
Pi=[interleaved(15,4,zt) for zt in zeta]                 # header pins
w0=[mul(g[0],a)^mul(g[1],b) for a,b in zip(Pi[0],Pi[1])] # gamma_0 = 0
c00,c10=coef(m0,w0)
m0e=m0[0::2]; m0o=m0[1::2]
Pi1=[P[0::2] for P in Pi]                                # Pi'_k = even part
for k in range(2): chk("Pi_k odd = zeta * even",Pi[k][1::2],[mul(zeta[k],v) for v in Pi1[k]])
p=[dot(Pi1[k],m0e) for k in range(2)]; q=[dot(Pi1[k],m0o) for k in range(2)]
chk("c0_0 = sum g_k p_k",c00,mul(g[0],p[0])^mul(g[1],p[1]))
chk("c1_0 = sum g_k (1+zeta_k)(p_k+q_k)",c10,mul(g[0],mul(1^zeta[0],p[0]^q[0]))^mul(g[1],mul(1^zeta[1],p[1]^q[1])))
m1=bind(m0,x0); Dst=interleaved(14,3,z)                  # fold-0 DEEP weights on pairs = on m_1
e=dot(Dst,m0e); o=dot(Dst,m0o)
chk("<D*,m_1> = (1+x0) e + x0 o",dot(Dst,m1),mul(1^x0,e)^mul(x0,o))
w1=[mul(gam0,a)^mul(gs,b) for a,b in zip(bind(w0,x0),Dst)]
c01,c11=coef(m1,w1)
m1e=m1[0::2]; m1o=m1[1::2]
Pi2=[P[0::2] for P in Pi1]; D1=Dst[0::2]
eps=[1^x0^mul(x0,zt) for zt in zeta]
for k in range(2):
    chk("bind(Pi_k,x0) = eps_k Pi'_k",bind(Pi[k],x0),[mul(eps[k],v) for v in Pi1[k]])
    chk("Pi'_k odd = zeta^2 * even",Pi1[k][1::2],[mul(mul(zeta[k],zeta[k]),v) for v in Pi2[k]])
chk("D* odd = z * even",Dst[1::2],[mul(z,v) for v in D1])
pp=[dot(Pi2[k],m1e) for k in range(2)]; qq=[dot(Pi2[k],m1o) for k in range(2)]
de=dot(D1,m1e); do=dot(D1,m1o)
for k in range(2): chk("beta_k = (1+x0)p+x0 q = p'+zeta^2 q'",mul(1^x0,p[k])^mul(x0,q[k]),pp[k]^mul(mul(zeta[k],zeta[k]),qq[k]))
chk("<D*,m_1> = d_e + z d_o",dot(Dst,m1),de^mul(z,do))
chk("c0_1 = gam0 sum g eps p' + g* d_e",c01,mul(gam0,mul(g[0],mul(eps[0],pp[0]))^mul(g[1],mul(eps[1],pp[1])))^mul(gs,de))
z2=[mul(t,t) for t in zeta]; z4=[mul(t,t) for t in z2]
chk("c1_1",c11,mul(gam0,mul(g[0],mul(eps[0],mul(1^z2[0],pp[0]^qq[0])))^mul(g[1],mul(eps[1],mul(1^z2[1],pp[1]^qq[1]))))^mul(gs,mul(1^z,de^do)))
m2=bind(m1,x1); w2=[mul(gam1,v) for v in bind(w1,x1)]    # all fold-1 DEEP scalars specialised to 0
c02,c12=coef(m2,w2)
Pi3=[P[0::2] for P in Pi2]; D2=D1[0::2]
eps1=[1^x1^mul(x1,t) for t in z2]; eta=1^x1^mul(x1,z)
for k in range(2):
    chk("bind(Pi'_k,x1) = eps'_k Pi''_k",bind(Pi1[k],x1),[mul(eps1[k],v) for v in Pi2[k]])
    chk("Pi''_k odd = zeta^4 * even",Pi2[k][1::2],[mul(z4[k],v) for v in Pi3[k]])
    chk("<Pi''_k,m_2> = (1+x1)p'+x1 q'",dot(Pi2[k],m2),mul(1^x1,pp[k])^mul(x1,qq[k]))
chk("bind(D*,x1) = eta D'",bind(Dst,x1),[mul(eta,v) for v in D1])
chk("D' odd = z^2 * even",D1[1::2],[mul(mul(z,z),v) for v in D2])
chk("<D',m_2> = (1+x1) d_e + x1 d_o",dot(D1,m2),mul(1^x1,de)^mul(x1,do))
m2e=m2[0::2]; m2o=m2[1::2]
ak=[dot(Pi3[k],m2e) for k in range(2)]; bk=[dot(Pi3[k],m2o) for k in range(2)]; as_=dot(D2,m2e); bs=dot(D2,m2o)
t=[mul(gam0,mul(g[k],mul(eps[k],eps1[k]))) for k in range(2)]
chk("c0_2",c02,mul(gam1,mul(t[0],ak[0])^mul(t[1],ak[1])^mul(gs,mul(eta,as_))))
chk("c1_2",c12,mul(gam1,mul(t[0],mul(1^z4[0],ak[0]^bk[0]))^mul(t[1],mul(1^z4[1],ak[1]^bk[1]))^mul(gs,mul(eta,mul(1^mul(z,z),as_^bs)))))
# tensor structure of the folded header pins for every fold f = 1..6: bind^f(Pi_k) odd = tau * even
xs=[x0,x1,x2,R(),R(),R()]; v=Pi[0]; zt=zeta[0]; z16=zt
for _ in range(4): z16=mul(z16,z16)
taus=[None,mul(zt,zt),z4[0],mul(z4[0],z4[0]),z16,mul(mul(z16,z16^nrm[0]),nin[1]),None]
w=mul(z16,z16^nrm[0]); taus[6]=mul(mul(w,w^nrm[1]),nin[2])
for f in range(1,7):
    v=bind(v,xs[f-1]); chk("fold %d: bind^f(Pi_1) odd = tau_f * even, tau_f = %s"%(f,["","zeta^2","zeta^4","zeta^8","zeta^16","X_2(zeta^16)","X_4(zeta^16)"][f]),v[1::2],[mul(taus[f],u) for u in v[0::2]])
    assert any(v)
print("ALL OK" if ok else "SOME FAILED")
