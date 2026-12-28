// REVIEW hunt: position pairs that pass RC13 but violate the rank equality on U.
// Their code (rc-cheap line, included verbatim): rc13(), ranks_U(), gen_pos() (position generator), field code G.
// My code: my_rc13() written from the tables of rc-cheap.md 2.1 with my own field arithmetic (u128 struct + own clmul),
// own novel-basis tables (from pcs/commitment.rs NovelBasis::scaled_at), own echelon.
#define main their_main
#include "their_rc13.c"
#undef main
// ---------------- my field ----------------
typedef __m128i fe;
static inline fe M_mul(fe a, fe b){
  __m128i lo=_mm_clmulepi64_si128(a,b,0x00), hi=_mm_clmulepi64_si128(a,b,0x11);
  __m128i mid=_mm_xor_si128(_mm_clmulepi64_si128(a,b,0x10),_mm_clmulepi64_si128(a,b,0x01));
  lo=_mm_xor_si128(lo,_mm_slli_si128(mid,8)); hi=_mm_xor_si128(hi,_mm_srli_si128(mid,8));
  const __m128i p=_mm_set_epi64x(0,0x87);
  __m128i t1=_mm_clmulepi64_si128(hi,p,0x01), t0=_mm_clmulepi64_si128(hi,p,0x00);
  lo=_mm_xor_si128(lo,t0); lo=_mm_xor_si128(lo,_mm_slli_si128(t1,8));
  return _mm_xor_si128(lo,_mm_clmulepi64_si128(_mm_srli_si128(t1,8),p,0x00)); }
static inline int M_z(fe a){ return _mm_movemask_epi8(_mm_cmpeq_epi8(a,_mm_setzero_si128()))==0xFFFF; }
static inline fe M_add(fe a, fe b){ return _mm_xor_si128(a,b); }
static inline fe M_one(void){ return _mm_set_epi64x(0,1); }
static inline fe M_bits(u64 x){ return _mm_set_epi64x(0,(long long)x); }
static inline fe M_from(G g){ return _mm_set_epi64x((long long)g.b,(long long)g.a); }
static fe M_inv(fe a){ fe r=M_one(), s=M_mul(a,a); for(int i=1;i<128;i++){ r=M_mul(r,s); s=M_mul(s,s);} return r; }
static fe M_norm[13], M_ninv[13]; static int M_init_done=0;
static void M_init(void){ for(int i=0;i<13;i++){ fe v=M_bits(1ULL<<i); for(int j=0;j<i;j++) v=M_mul(v,M_add(v,M_norm[j])); M_norm[i]=v; M_ninv[i]=M_inv(v);} M_init_done=1; }
// X_n(z), n < 2^log  (NovelBasis::scaled_at)
static void M_X(fe z, int log, fe*out){ int len=1; out[0]=M_one(); fe v=z; for(int i=0;i<log;i++){ fe nz=M_mul(v,M_ninv[i]); for(int j=0;j<len;j++) out[len+j]=M_mul(out[j],nz); len*=2; v=M_mul(v,M_add(v,M_norm[i])); } }
// echelon
typedef struct { int C,n; fe*B; int*pc; } ME;
static void ME_new(ME*e,int C,int cap){ e->C=C; e->n=0; e->B=_mm_malloc((size_t)C*cap*16,16); e->pc=malloc(cap*sizeof(int)); }
static void ME_free(ME*e){ _mm_free(e->B); free(e->pc); }
static int ME_add(ME*e, fe*v){ int C=e->C; for(int i=0;i<e->n;i++){ fe f=v[e->pc[i]]; if(M_z(f)) continue; fe*b=e->B+(size_t)i*C; for(int j=0;j<C;j++) v[j]=M_add(v[j],M_mul(f,b[j])); }
  int p=-1; for(int j=0;j<C;j++) if(!M_z(v[j])){p=j;break;} if(p<0) return 0; fe iv=M_inv(v[p]); fe*b=e->B+(size_t)e->n*C; for(int j=0;j<C;j++) b[j]=M_mul(iv,v[j]); e->pc[e->n++]=p; return 1; }
// reduce v by echelon (no insert)
static void ME_red(const ME*e, fe*v){ int C=e->C; for(int i=0;i<e->n;i++){ fe f=v[e->pc[i]]; if(M_z(f)) continue; const fe*b=e->B+(size_t)i*C; for(int j=0;j<C;j++) v[j]=M_add(v[j],M_mul(f,b[j])); } }
// my RC13. returns 1 pass / 0 reject; *add = number of independent targets
static int my_rc13(const Chal*c, const int*pos0, const int*pos1, int*addo){
  if(!M_init_done) M_init();
  fe x[7]; for(int g=0;g<7;g++){ x[g]=M_from(c->x[g]); if(M_z(x[g])||M_z(M_add(x[g],M_one()))) { if(addo)*addo=-1; return 0; } }
  int ku[53], nk=0; for(int k=0;k<64;k++) if(k<24||k>=35) ku[nk++]=k;
  fe ep[3][2]; for(int h=0;h<3;h++){ ep[h][0]=M_add(M_one(),x[4+h]); ep[h][1]=x[4+h]; }
  fe e1v[8]; for(int l=0;l<8;l++) e1v[l]=M_mul(M_mul(ep[0][l&1],ep[1][(l>>1)&1]),ep[2][(l>>2)&1]);
  // B1 echelon (rows X_k(beta_q) on K_U)
  ME b1; ME_new(&b1,53,33); fe T[8192]; fe row[53];
  for(int q=0;q<33;q++){ M_X(M_bits((u64)pos1[q]),6,T); for(int j=0;j<53;j++) row[j]=T[ku[j]]; ME_add(&b1,row); }
  // back-reduce b1 so that reducing a vector leaves it supported on free columns: use full reduction by repeated passes (rows are echelon by first pivot; do RREF)
  for(int i=b1.n-1;i>=0;i--) for(int a=0;a<i;a++){ fe f=b1.B[(size_t)a*53+b1.pc[i]]; if(M_z(f)) continue; for(int j=0;j<53;j++) b1.B[(size_t)a*53+j]=M_add(b1.B[(size_t)a*53+j],M_mul(f,b1.B[(size_t)i*53+j])); }
  char isp[53]; memset(isp,0,53); for(int i=0;i<b1.n;i++) isp[b1.pc[i]]=1; int fr[53], nf=0; for(int j=0;j<53;j++) if(!isp[j]) fr[nf++]=j;
  fe e1i=M_inv(e1v[0]);
  int C=7*nf; ME e; ME_new(&e,C,102); fe*v=_mm_malloc((size_t)(C>0?C:1)*16,16);
  int add=0, tgt=0;
  // helper: push u (8) (x) w (64, indexed by block)
  #define PUSH(U,Wb,ISTGT) do{ fe lam[7]; fe c0=M_mul((U)[0],e1i); for(int l=1;l<8;l++) lam[l-1]=M_add((U)[l],M_mul(c0,e1v[l])); \
      fe ww[53]; for(int j=0;j<53;j++) ww[j]=(Wb)[ku[j]]; ME_red(&b1,ww); \
      for(int l=0;l<7;l++) for(int j=0;j<nf;j++) v[l*nf+j]=M_mul(lam[l],ww[fr[j]]); \
      int ind=ME_add(&e,v); if(ISTGT){ tgt++; add+=ind; } }while(0)
  fe u[8], w[64], T2[8192];
  // 58 level-0 slices
  for(int p=0;p<58;p++){ M_X(M_bits((u64)pos0[p]),9,T); for(int l=0;l<8;l++) u[l]=T[l]; for(int k=0;k<64;k++) w[k]=T[8*k]; PUSH(u,w,0); }
  // fold-3 slices (5) and pins (2)
  for(int i=0;i<7;i++){ fe z = i<5 ? M_from(c->pt[3][i]) : M_from(c->pin[i-5]); M_X(z,9,T); for(int l=0;l<8;l++) u[l]=T[l]; for(int k=0;k<64;k++) w[k]=T[8*k]; PUSH(u,w,0); }
  // DEEP rows of folds 4,5,6
  for(int g=0;g<3;g++) for(int i=0;i<5;i++){ fe z=M_from(c->pt[4+g][i]); M_X(z,8,T); // need X_{k<<(2-g)} for k<64 -> index < 64*4=256; X_{l'>>(g+1)} index<4
    for(int k=0;k<64;k++) w[k]=T[k<<(2-g)];
    for(int b=0;b<2;b++){ for(int l=0;l<8;l++){ if(((l>>g)&1)!=b){ u[l]=_mm_setzero_si128(); continue; } fe eq=M_one(); for(int h=0;h<g;h++) eq=M_mul(eq,ep[h][(l>>h)&1]); u[l]=M_mul(eq,T[l>>(g+1)]); } PUSH(u,w,0); } }
  // targets
  for(int i=0;i<2;i++){ fe z=M_from(c->pt[2][i]); M_X(z,10,T2); for(int l=0;l<8;l++) u[l]=T2[2*l]; for(int k=0;k<64;k++) w[k]=T2[16*k]; PUSH(u,w,1); }
  for(int i=0;i<2;i++){ fe z=M_from(c->pt[3][i]); M_X(z,9,T2); for(int l=0;l<8;l++) u[l]=(l&1)?T2[l-1]:_mm_setzero_si128(); for(int k=0;k<64;k++) w[k]=T2[8*k]; PUSH(u,w,1); }
  for(int i=0;i<3;i++){ fe z=M_from(c->pt[4][i]); M_X(z,8,T2); for(int l=0;l<8;l++) u[l]=((l>>1)&1)?M_mul(ep[0][l&1],T2[(l>>1)-1]):_mm_setzero_si128(); for(int k=0;k<64;k++) w[k]=T2[4*k]; PUSH(u,w,1); }
  ME_free(&e); ME_free(&b1); _mm_free(v); if(addo)*addo=add; return add==7 && tgt==7; }
// mutate: replace m random entries of a position set by uniform positions (distinct)
static void mutate(int*pos,int n,int m){ for(int t=0;t<m;t++){ int i=(int)(rnd64()%n); for(;;){ int x=(int)(rnd64()%NN); int dup=0; for(int j=0;j<n;j++) if(pos[j]==x){dup=1;break;} if(!dup){pos[i]=x;break;} } } }
int main(int argc,char**argv){
  basis_init(); if(!gf_selftest()){ printf("SELFTEST FAIL\n"); return 1; }
  { int j=0; for(int k=0;k<NB;k++) if(k<PADB||k>=KB) KU[j++]=k; }
  // my field selftest against their bit-serial reference
  RS=777; for(int i=0;i<2000;i++){ G a=grand(), b=grand(); G r=gmul_ref(a,b); fe m=M_mul(M_from(a),M_from(b)); if(!M_z(M_add(m,M_from(r)))){ printf("MY SELFTEST FAIL\n"); return 1; } }
  const char*p0s=arg_s(argc,argv,"pos0","rand"), *p1s=arg_s(argc,argv,"pos1","rand"); long seed0=arg_i(argc,argv,"seed",1), trials=arg_i(argc,argv,"trials",1);
  int m0=(int)arg_i(argc,argv,"mut0",0), m1=(int)arg_i(argc,argv,"mut1",0), doU=(int)arg_i(argc,argv,"u",1), boolx=(int)arg_i(argc,argv,"boolx",-1), samept=(int)arg_i(argc,argv,"samept",0);
  long n=0, pm=0, pt_=0, dis=0, viol=0, rev=0, ueq=0; static int pos0[Q0], pos1[Q1]; Chal c;
  for(long seed=seed0; seed<seed0+trials; seed++){
    RS=0xD1CEB00CULL+(u64)seed*104723; gen_pos(p0s,pos0,Q0); gen_pos(p1s,pos1,Q1); if(m0) mutate(pos0,Q0,m0); if(m1) mutate(pos1,Q1,m1);
    for(int g=0;g<7;g++) c.x[g]=grand_gen(); for(int p=0;p<2;p++){ c.zh[p]=grand(); c.pin[p]=grand(); }
    for(int f=0;f<7;f++) for(int i=0;i<NS;i++) c.pt[f][i]=grand();
    if(boolx>=0 && boolx<7) c.x[boolx]=g1();
    if(samept==1){ c.pt[3][1]=c.pt[3][0]; }            // repeated DEEP point (degenerate challenge)
    if(samept==2){ c.pt[4][1]=gbits((u64)pos0[0]); }   // DEEP point on a domain point
    int r1,dq,at; int okT=rc13(&c,pos0,pos1,&r1,&dq,&at,NULL); int am; int okM=my_rc13(&c,pos0,pos1,&am);
    int rnc=-1,rT=-1; if(doU){ ranks_U(&c,pos0,pos1,&rnc,&rT); }
    n++; pm+=okM; pt_+=okT; if(okM!=okT || (okT && am!=at)) { dis++; printf("DISAGREE seed=%ld pos0=%s pos1=%s mine=%d(%d) theirs=%d(%d)\n",seed,p0s,p1s,okM,am,okT,at); }
    if(doU){ int eq=(rT==rnc+13); ueq+=eq; if(okM && !eq){ viol++; printf("VIOLATION seed=%ld pos0=%s pos1=%s mut=%d,%d rnc=%d rT=%d\n",seed,p0s,p1s,m0,m1,rnc,rT); }
      if(!okM && eq){ rev++; printf("REVERSE seed=%ld pos0=%s pos1=%s mut=%d,%d add=%d rnc=%d rT=%d\n",seed,p0s,p1s,m0,m1,am,rnc,rT); } }
    if(arg_i(argc,argv,"print",0)){ printf("PRINT mine=%d add=%d rnc=%d rT=%d pos0=",okM,am,rnc,rT); for(int i=0;i<Q0;i++) printf("%s%d",i?".":"",pos0[i]); printf(" pos1="); for(int i=0;i<Q1;i++) printf("%s%d",i?".":"",pos1[i]); printf("\n"); }
    fflush(stdout); }
  printf("SUM pos0=%s pos1=%s mut=%d,%d boolx=%d samept=%d seeds=%ld+%ld n=%ld mine_pass=%ld theirs_pass=%ld disagree=%ld U_equal=%ld VIOL(pass&!Ueq)=%ld REV(reject&Ueq)=%ld\n",p0s,p1s,m0,m1,boolx,samept,seed0,trials,n,pm,pt_,dis,ueq,viol,rev);
  return 0; }
