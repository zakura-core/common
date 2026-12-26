// l1lab.c: level-1 numeric lab for the Hinoki unsalted row condition (Recovery stand-in
// Policy::new(15,[6,8],18,3,30100,Some([14,10]))).  Row builder, field, novel basis, mixer and additive FFT are
// copied from formal/experiments/models/exceptional/exc.c (itself written from src/pcs/beep/mod.rs prove_or_verify,
// compact_mask.rs, commitment.rs).  New here:
//  * separate RNG streams: challenges (-cseed), data q (-qseed), mixer pi+scales (-pseeds a,b,c), sampling (-sseed)
//    so that one position set / challenge set can be paired with several pad selections;
//  * U pass (pi-free): kernels of nc, of T_0 = nc + coef rows at gamma_0 = 0, and of the real view V (per mixer),
//    on a random subspace of F^U;  per level-1 row x:  dnc = rank(lanes x mod nc), dU = rank(lanes x mod T_0),
//    dUV = rank(lanes x mod V) on F^U.   (K0): rank(coef0 mod nc) = 13.   (K_x): rank(coef0 mod nc+lanes x) = 13,
//    equivalent to  rc0 + dU - dnc = 13.
//  * pad pass per mixer: matrix V*G by pull-back (independent of the fold-evaluation path used by the self-test),
//    dpad = rank of lanes of x on ker(V G)  (the true a' - a at random scales).
//  * Spec predictor: pred = 7 - dim{ vbar in B/e1 : vbar (x) cbar(x) in span{ abar(p) (x) bbar(p>>3) : p in Q0 } },
//    cbar, bbar taken in C_K / span{ c(y)|K : y in Q1 }   (Theorem E1(c) of hall-exceptional.md, exact rel. Spec).
// build: gcc -O3 -march=native -o l1lab l1lab.c
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <immintrin.h>
#include <time.h>
static double tick(void){ static clock_t last=0; clock_t now=clock(); double d=(double)(now-last)/CLOCKS_PER_SEC; last=now; return d; }
#define TM(name) if(getenv("L1TIME")) fprintf(stderr,"TIME %-22s %.2f\n",name,tick());

typedef __m128i F;
static inline F fz(void){return _mm_setzero_si128();}
static inline F fone(void){return _mm_set_epi64x(0,1);}
static inline F fadd(F a,F b){return _mm_xor_si128(a,b);}
static inline int fis0(F a){return _mm_testz_si128(a,a);}
static inline F fmul(F a,F b){
  F t0=_mm_clmulepi64_si128(a,b,0x00);
  F t1=_mm_xor_si128(_mm_clmulepi64_si128(a,b,0x10),_mm_clmulepi64_si128(a,b,0x01));
  F t2=_mm_clmulepi64_si128(a,b,0x11);
  F lo=_mm_xor_si128(t0,_mm_slli_si128(t1,8));
  F hi=_mm_xor_si128(t2,_mm_srli_si128(t1,8));
  const F P=_mm_set_epi64x(0,0x87);
  F u=_mm_clmulepi64_si128(hi,P,0x01);
  lo=_mm_xor_si128(lo,_mm_slli_si128(u,8));
  F h2=_mm_xor_si128(hi,_mm_srli_si128(u,8));
  F v=_mm_clmulepi64_si128(h2,P,0x00);
  return _mm_xor_si128(lo,v);
}
static F finv(F a){ F r=fone(); F s=a; for(int i=1;i<128;i++){ s=fmul(s,s); r=fmul(r,s);} return r; }
static inline F fbits(uint64_t x){return _mm_set_epi64x(0,(long long)x);}
static inline __m512i vmul(__m512i a, __m512i b){ const __m512i K=_mm512_set1_epi64(0x87);
  __m512i p00=_mm512_clmulepi64_epi128(a,b,0x00), p11=_mm512_clmulepi64_epi128(a,b,0x11);
  __m512i mid=_mm512_xor_si512(_mm512_clmulepi64_epi128(a,b,0x10),_mm512_clmulepi64_epi128(a,b,0x01));
  __m512i lo=_mm512_xor_si512(p00,_mm512_bslli_epi128(mid,8)), hi=_mm512_xor_si512(p11,_mm512_bsrli_epi128(mid,8));
  __m512i t1=_mm512_clmulepi64_epi128(hi,K,0x01);
  lo=_mm512_xor_si512(lo,_mm512_bslli_epi128(t1,8)); hi=_mm512_xor_si512(hi,_mm512_bsrli_epi128(t1,8));
  return _mm512_xor_si512(lo,_mm512_clmulepi64_epi128(hi,K,0x00)); }
static void axpy(F*dst,const F*src,F f,long n){ long c=0; __m512i b=_mm512_broadcast_i32x4(f);
  for(;c+4<=n;c+=4){ __m512i a=_mm512_loadu_si512((const void*)(src+c)); __m512i d=_mm512_loadu_si512((const void*)(dst+c));
    _mm512_storeu_si512((void*)(dst+c),_mm512_xor_si512(d,vmul(a,b))); }
  for(;c<n;c++) dst[c]=fadd(dst[c],fmul(f,src[c])); }
static F dot(const F*a,const F*b,long n){ long c=0; __m512i acc=_mm512_setzero_si512();
  for(;c+4<=n;c+=4) acc=_mm512_xor_si512(acc,vmul(_mm512_loadu_si512((const void*)(a+c)),_mm512_loadu_si512((const void*)(b+c))));
  F s=_mm_xor_si128(_mm_xor_si128(_mm512_extracti32x4_epi32(acc,0),_mm512_extracti32x4_epi32(acc,1)),_mm_xor_si128(_mm512_extracti32x4_epi32(acc,2),_mm512_extracti32x4_epi32(acc,3)));
  for(;c<n;c++) s=fadd(s,fmul(a[c],b[c])); return s; }
static F dot_stride(const F*b,const F*v,long n,int stride){ F s=fz(); for(long i=0;i<n;i++) s=fadd(s,fmul(b[i],v[i*stride])); return s; }

typedef struct { uint64_t s[2]; } Rng;
static uint64_t rnd64r(Rng*r){ uint64_t s0=r->s[0],s1=r->s[1],x=s0+s1; s1^=s0;
  r->s[0]=((s0<<24)|(s0>>40))^s1^(s1<<16); r->s[1]=(s1<<37)|(s1>>27); return x; }
static void seedr(Rng*r,uint64_t s){ r->s[0]=s*0x9E3779B97F4A7C15ULL+1; r->s[1]=s^0xD1B54A32D192ED03ULL; for(int i=0;i<20;i++)rnd64r(r); }
static Rng Gc,Gq,Gm,Gs,Gp; static Rng *cur=&Gc;
static F frandr(Rng*r){ uint64_t a=rnd64r(r),b=rnd64r(r); return _mm_set_epi64x((long long)a,(long long)b); }
static F frand(void){ return frandr(cur); }
static F frandnz(void){ F x; do x=frand(); while(fis0(x)); return x; }

#define MAXLOG 20
static F norm[MAXLOG], ninv[MAXLOG];
static void basis_init(void){
  for(int i=0;i<MAXLOG;i++){ F v=fbits(1ULL<<i); for(int j=0;j<i;j++) v=fmul(v,fadd(v,norm[j])); norm[i]=v; ninv[i]=finv(v);} }
static void basis_at(int log,F point,F w,F*out){
  out[0]=w; F value=point; size_t len=1;
  for(int i=0;i<log;i++){ F n=fmul(value,ninv[i]); for(size_t j=0;j<len;j++) out[len+j]=fmul(out[j],n); len*=2; value=fmul(value,fadd(value,norm[i])); }
}
static F subspace(int i,F point){ for(int j=0;j<i;j++) point=fmul(point,fadd(point,norm[j])); return fmul(point,ninv[i]); }
static void iew(int log,int lanes_log,F z,F*out){
  int lanes=1<<lanes_log; F lp=z; for(int i=0;i<lanes_log;i++) lp=fmul(lp,lp);
  size_t n=(size_t)1<<(log-lanes_log); F*outer=aligned_alloc(64,n*sizeof(F)); basis_at(log-lanes_log,lp,fone(),outer);
  F pw[64]; F p=fone(); for(int j=0;j<lanes;j++){pw[j]=p;p=fmul(p,z);}
  for(size_t i=0;i<n;i++) for(int j=0;j<lanes;j++) out[i*lanes+j]=fmul(outer[i],pw[j]);
  free(outer);
}
static void evaluate_coset(F*values,int log,int lanes,F offset,F**tw){
  F shifts[MAXLOG]; for(int i=0;i<log;i++){ shifts[i]=fmul(offset,ninv[i]); offset=fmul(offset,fadd(offset,norm[i])); }
  for(int i=log-1;i>=0;i--){ size_t bw=(size_t)lanes<<(i+1); size_t nb=((size_t)lanes<<log)/bw;
    for(size_t k=0;k<nb;k++){ F t=fadd(tw[i][k],shifts[i]); F*lo=values+k*bw,*hi=lo+bw/2;
      axpy(lo,hi,t,(long)(bw/2)); for(size_t j=0;j<bw/2;j++) hi[j]=fadd(hi[j],lo[j]); } }
}
static F** twiddles(int log){ F**tw=malloc(log*sizeof(F*));
  for(int i=0;i<log;i++){ size_t n=(size_t)1<<(log-i-1); tw[i]=aligned_alloc(64,(n<4?4:n)*sizeof(F)); tw[i][0]=fz(); size_t len=1;
    for(int bit=i+1;bit<log;bit++){ F d=subspace(i,fbits(1ULL<<bit)); for(size_t j=0;j<len;j++) tw[i][len+j]=fadd(tw[i][j],d); len*=2; } }
  return tw; }

static int PL=15,L0=4,L1=3,RATE0=6,RATE1=8,Q0=37,Q1=28,PADS=2048;
static int NS0[8]={6,6,5,5}, NS1[8]={5,5,5}, NPIN1=2;
static long A=30100;
static int N,FL,first_block,start;
static int *padof; static F *scale;
static void layout(void){ N=1<<PL; FL=1<<(L0+L1); start=N-A; first_block=start-start%FL;
  if(first_block<PADS){fprintf(stderr,"layout invalid\n");exit(1);}
  padof=malloc(N*sizeof(int)); scale=aligned_alloc(64,N*sizeof(F)); }
static void mixer(uint64_t seed){
  seedr(&Gm,seed); cur=&Gm;
  for(int i=0;i<N;i++){padof[i]=-1;scale[i]=fz();}
  int *avail=malloc(PADS*sizeof(int));
  for(int lane=0;lane<FL;lane++){
    int na=0; for(int i=0;i<PADS;i++) if(i%FL!=lane) avail[na++]=i;
    int i=0;
    for(int pos=first_block+lane;pos<N;pos+=FL,i++){
      int rem=na-i; if(rem<=0){fprintf(stderr,"out of pads\n");exit(1);}
      int j=i+(int)(rnd64r(&Gm)%(uint64_t)rem); int t=avail[i];avail[i]=avail[j];avail[j]=t;
      padof[pos]=avail[i]; scale[pos]=frandnz();
    }
  }
  free(avail); cur=&Gc;
}
typedef struct { int kind,nf,a,b,c; F*w; char tag[16]; } Func;
static Func *fn; static int nfn=0;
static F xs[32];
static F *bq0,*bq1;
static int idx0[512], idx1[512];
static uint64_t cseed=1,qseed=1;
static void add_dense(const F*w,int nf,const char*tag){ size_t len=(size_t)N>>nf; Func*f=&fn[nfn++]; f->kind=0; f->nf=nf; f->w=aligned_alloc(64,len*sizeof(F)); memcpy(f->w,w,len*sizeof(F)); strncpy(f->tag,tag,15); }
// kind 3: w has half length; value = <w, even(m_nf)> (c=0), <w, odd(m_nf)> (c=1), <w, even+odd> (c=2)
static void add_half(const F*w,int nf,int par,const char*tag){ size_t len=((size_t)N>>nf)/2; Func*f=&fn[nfn++]; f->kind=3; f->nf=nf; f->c=par; f->w=aligned_alloc(64,len*sizeof(F)); memcpy(f->w,w,len*sizeof(F)); strncpy(f->tag,tag,15); }
static void add_row(int level,int q,int lane,const char*tag){ Func*f=&fn[nfn++]; f->kind=1; f->a=level; f->b=q; f->c=lane; f->nf= level==0?0:L0; f->w=0; strncpy(f->tag,tag,15); }
static void add_final(int k){ Func*f=&fn[nfn++]; f->kind=2; f->a=k; f->nf=L0+L1; f->w=0; strncpy(f->tag,"final",15); }
static void bind_low(F*w,size_t len,F x){ for(size_t i=0;i<len/2;i++) w[i]=fadd(w[2*i],fmul(x,fadd(w[2*i+1],w[2*i]))); }
// qmode 1: gamma_0 = 0 (T_0; mixer not used).  qmode 0: real view V with ext_s(q), q from Gq, mixer must be set.
static void build_view(int qmode){
  seedr(&Gc,cseed); seedr(&Gq,qseed); cur=&Gc;
  F*W=aligned_alloc(64,N*sizeof(F)); F*tmp=aligned_alloc(64,N*sizeof(F)); F*dw[16];
  for(int i=0;i<16;i++) dw[i]=aligned_alloc(64,N*sizeof(F));
  for(int i=0;i<N;i++) W[i]=fz();
  if(qmode==0) for(int pos=start;pos<N;pos++){ F q=frandr(&Gq); W[pos]=q; W[padof[pos]]=fadd(W[padof[pos]],fmul(scale[pos],q)); }
  F g0=frand();
  for(int i=0;i<N;i++) W[i]=fmul(g0,W[i]);
  for(int s=0;s<2;s++){ F z=frand(); iew(PL,L0,z,tmp); add_dense(tmp,0,"bind"); F g=frand(); for(int i=0;i<N;i++) W[i]=fadd(W[i],fmul(g,tmp[i])); }
  int log=PL, nf=0;
  for(int level=0;level<2;level++){
    int lanes_log= level==0?L0:L1;
    int rowlog=log-lanes_log;
    for(int fold=0;fold<lanes_log;fold++){
      log--; int ns= level==0?NS0[fold]:NS1[fold]; size_t half=(size_t)1<<log;
      char tg[16];
      for(int s=0;s<ns;s++){ F z=frand();
        if(level==0&&fold==0) iew(log,lanes_log-1,z,dw[s]); else basis_at(log,z,fone(),dw[s]);
        snprintf(tg,16,"deep%d",nf);
        for(int b=0;b<2;b++) add_half(dw[s],nf,b,tg);
      }
      snprintf(tg,16,"coef%d",nf);
      for(size_t a=0;a<half;a++) tmp[a]=W[2*a]; add_half(tmp,nf,0,tg);
      for(size_t a=0;a<half;a++) tmp[a]=fadd(W[2*a],W[2*a+1]); add_half(tmp,nf,2,tg);
      F x=frandnz(); xs[nf++]=x; bind_low(W,2*half,x);
      F g=frand(); for(size_t i=0;i<half;i++) W[i]=fmul(g,W[i]);
      for(int s=0;s<ns;s++){ F gs=frand(); for(size_t i=0;i<half;i++) W[i]=fadd(W[i],fmul(gs,dw[s][i])); }
    }
    size_t len=(size_t)1<<log;
    if(level==1){ for(size_t i=0;i<len;i++) add_final((int)i); }
    else { F g=frand(); for(size_t i=0;i<len;i++) W[i]=fmul(g,W[i]);
      for(int s=0;s<NPIN1;s++){ F z=frand(); basis_at(log,z,fone(),tmp); add_dense(tmp,nf,"pin1"); F gs=frand(); for(size_t i=0;i<len;i++) W[i]=fadd(W[i],fmul(gs,tmp[i])); } }
    int nq= level==0?Q0:Q1; int*idx= level==0?idx0:idx1;
    int lanes=1<<lanes_log; size_t ncoef=(size_t)1<<rowlog;
    F*bq=aligned_alloc(64,(size_t)nq*ncoef*sizeof(F)); if(level==0){ if(bq0)free(bq0); bq0=bq;} else { if(bq1)free(bq1); bq1=bq; }
    for(int q=0;q<nq;q++){
      basis_at(rowlog,fbits((uint64_t)idx[q]),fone(),bq+(size_t)q*ncoef);
      for(int lane=0;lane<lanes;lane++) add_row(level,q,lane,level==0?"row0":"row1");
      if(level==0){ F gs=frand(); for(size_t i=0;i<ncoef;i++) W[i]=fadd(W[i],fmul(gs,bq[(size_t)q*ncoef+i])); }
    }
  }
  free(W);free(tmp);for(int i=0;i<16;i++)free(dw[i]);
}
static void free_view(int from){ for(int r=from;r<nfn;r++) if(fn[r].w) { free(fn[r].w); fn[r].w=0; } nfn=from; }
static int iscoef(const Func*f){ return !strncmp(f->tag,"coef",4)||!strncmp(f->tag,"vcoef",5); }
static F *EOS[8][3];   // per message: even, odd, even+odd parts of m_f, f < L0+L1
static void fold_all(const F*m,F**fo){ int nfo=L0+L1; memcpy(fo[0],m,(size_t)N*sizeof(F));
  for(int f=0;f<nfo;f++){ size_t len=(size_t)N>>f; const F*w=fo[f]; F*o=fo[f+1]; F x=xs[f];
    if(!EOS[f][0]) for(int t=0;t<3;t++) EOS[f][t]=aligned_alloc(64,(len/2+4)*sizeof(F));
    F*E=EOS[f][0],*O=EOS[f][1],*S=EOS[f][2];
    for(size_t i=0;i<len/2;i++){ E[i]=w[2*i]; O[i]=w[2*i+1]; S[i]=fadd(w[2*i],w[2*i+1]); }
    memcpy(o,E,(len/2)*sizeof(F)); axpy(o,S,x,(long)(len/2)); } }
static F *LG=0; // optional lane-gathered copy of m_0: LG[l*2048+a] = m[16a+l] (speeds up opened level-0 lanes; same values)
static void gather(const F*m){ size_t nc=(size_t)1<<(PL-L0); int lanes=1<<L0; if(!LG) LG=aligned_alloc(64,(size_t)N*sizeof(F)); for(size_t a=0;a<nc;a++) for(int l=0;l<lanes;l++) LG[(size_t)l*nc+a]=m[a*lanes+l]; }
static F eval_one(const Func*f,F**fo){
  if(f->kind==0) return dot(f->w,fo[f->nf],(long)((size_t)N>>f->nf));
  if(f->kind==3) return dot(f->w,EOS[f->nf][f->c],(long)(((size_t)N>>f->nf)/2));
  if(f->kind==1){ if(f->a==0 && LG){ size_t nc=(size_t)1<<(PL-L0); return dot(bq0+(size_t)f->b*nc,LG+(size_t)f->c*nc,(long)nc); }
    if(f->a==0){ size_t nc=(size_t)1<<(PL-L0); return dot_stride(bq0+(size_t)f->b*nc,fo[0]+f->c,(long)nc,1<<L0); }
    else { size_t nc=(size_t)1<<(PL-L0-L1); return dot_stride(bq1+(size_t)f->b*nc,fo[L0]+f->c,(long)nc,1<<L1); } }
  return fo[L0+L1][f->a];
}
// pull-back of functional to a weight vector on m_0 (independent path)
static void pullback(const Func*f,F*w0){
  int nf=f->nf; F eq[128]; eq[0]=fone(); int n=1;
  for(int g=0;g<nf;g++){ for(int i=0;i<n;i++){ F hi=fmul(eq[i],xs[g]); eq[n+i]=hi; eq[i]=fadd(eq[i],hi); } n*=2; }
  size_t len=(size_t)N>>nf;
  if(f->kind==0){ for(size_t i=0;i<len;i++){ F w=f->w[i]; for(int c=0;c<n;c++) w0[i*n+c]=fmul(eq[c],w); } }
  else if(f->kind==3){ for(size_t i=0;i<len;i++){ F w= (f->c==2 || (int)(i&1)==f->c)? f->w[i>>1]: fz(); for(int c=0;c<n;c++) w0[i*n+c]=fmul(eq[c],w); } }
  else if(f->kind==1){ int lanes= f->a==0?(1<<L0):(1<<L1); size_t nc=len/lanes; const F*b= f->a==0? bq0+(size_t)f->b*nc : bq1+(size_t)f->b*nc;
    for(int i=0;i<N;i++) w0[i]=fz();
    for(size_t i=0;i<nc;i++){ F w=b[i]; size_t t=i*lanes+f->c; for(int c=0;c<n;c++) w0[t*n+c]=fmul(eq[c],w); } }
  else { for(int i=0;i<N;i++) w0[i]=fz(); for(int c=0;c<n;c++) w0[(size_t)f->a*n+c]=eq[c]; }
}
static int rref_full=1;
// row echelon form with unit pivots.  rref_full=1: fully reduced (small matrices).  rref_full=0: forward elimination only,
// blocked (right-looking, panel of BLK columns) so that the trailing update of a row applies a whole block of pivots while
// the row is in cache.  Pivot choice (first nonzero row at or below the current rank, column by column) and all values are
// identical to the unblocked algorithm.
#define BLK 24
static int rref(F*M,int nrows,int nc,int*pivcol){
  int r=0;
  if(rref_full){
    for(int c=0;c<nc&&r<nrows;c++){
      int p=-1; for(int i=r;i<nrows;i++) if(!fis0(M[(size_t)i*nc+c])){p=i;break;}
      if(p<0) continue;
      if(p!=r){ for(int j=0;j<nc;j++){F t=M[(size_t)p*nc+j];M[(size_t)p*nc+j]=M[(size_t)r*nc+j];M[(size_t)r*nc+j]=t;} }
      F iv=finv(M[(size_t)r*nc+c]); F*pr=M+(size_t)r*nc; for(int j=c;j<nc;j++) pr[j]=fmul(pr[j],iv);
      for(int i=0;i<nrows;i++){ if(i==r) continue; F*ri=M+(size_t)i*nc; F f=ri[c]; if(fis0(f)) continue; axpy(ri+c,pr+c,f,nc-c); }
      pivcol[r++]=c;
    }
    return r;
  }
  F*Pn=aligned_alloc(64,(size_t)nrows*BLK*sizeof(F)); F*L=aligned_alloc(64,(size_t)nrows*BLK*sizeof(F)); F*sw=aligned_alloc(64,(size_t)nc*sizeof(F)); F invs[BLK];
  for(int c0=0;c0<nc&&r<nrows;c0+=BLK){
    int b= nc-c0<BLK? nc-c0: BLK; int r0=r; int nrem=nrows-r0; int tr=c0+b; int ntr=nc-tr;
    for(int i=0;i<nrem;i++){ memcpy(Pn+(size_t)i*BLK,M+(size_t)(r0+i)*nc+c0,(size_t)b*sizeof(F)); for(int t=0;t<BLK;t++) L[(size_t)i*BLK+t]=fz(); }
    int np=0;
    for(int j=0;j<b&&np<nrem;j++){
      int p=-1; for(int i=np;i<nrem;i++) if(!fis0(Pn[(size_t)i*BLK+j])){p=i;break;}
      if(p<0) continue;
      if(p!=np){ F t; for(int k=0;k<BLK;k++){ t=Pn[(size_t)p*BLK+k];Pn[(size_t)p*BLK+k]=Pn[(size_t)np*BLK+k];Pn[(size_t)np*BLK+k]=t; t=L[(size_t)p*BLK+k];L[(size_t)p*BLK+k]=L[(size_t)np*BLK+k];L[(size_t)np*BLK+k]=t; }
        if(ntr>0){ F*ra=M+(size_t)(r0+p)*nc+tr,*rb=M+(size_t)(r0+np)*nc+tr; memcpy(sw,ra,(size_t)ntr*sizeof(F)); memcpy(ra,rb,(size_t)ntr*sizeof(F)); memcpy(rb,sw,(size_t)ntr*sizeof(F)); } }
      F iv=finv(Pn[(size_t)np*BLK+j]); invs[np]=iv; F*pr=Pn+(size_t)np*BLK; for(int k=j;k<b;k++) pr[k]=fmul(pr[k],iv);
      for(int i=np+1;i<nrem;i++){ F*ri=Pn+(size_t)i*BLK; F f=ri[j]; if(fis0(f)) continue; for(int k=j;k<b;k++) ri[k]=fadd(ri[k],fmul(f,pr[k])); L[(size_t)i*BLK+np]=f; }
      pivcol[r0+np]=c0+j; np++;
    }
    // write the panel back
    for(int i=0;i<nrem;i++) memcpy(M+(size_t)(r0+i)*nc+c0,Pn+(size_t)i*BLK,(size_t)b*sizeof(F));
    if(ntr>0){
      for(int t=0;t<np;t++){ F*row=M+(size_t)(r0+t)*nc+tr; for(int u=0;u<t;u++){ F f=L[(size_t)t*BLK+u]; if(!fis0(f)) axpy(row,M+(size_t)(r0+u)*nc+tr,f,ntr); }
        F iv=invs[t]; __m512i bv=_mm512_broadcast_i32x4(iv); long c=0; for(;c+4<=ntr;c+=4) _mm512_storeu_si512((void*)(row+c),vmul(_mm512_loadu_si512((const void*)(row+c)),bv)); for(;c<ntr;c++) row[c]=fmul(row[c],iv); }
      for(int i=np;i<nrem;i++){ F*row=M+(size_t)(r0+i)*nc+tr; for(int t=0;t<np;t++){ F f=L[(size_t)i*BLK+t]; if(!fis0(f)) axpy(row,M+(size_t)(r0+t)*nc+tr,f,ntr); } }
    }
    r+=np;
  }
  free(Pn);free(L);free(sw);
  return r;
}
// kernel vector from a (non-reduced) row echelon form with unit pivots, by back substitution
static void kernel_vec_ech(const F*M,int rank,int nc,const int*pivcol,F*k,Rng*rg){
  char*isp=calloc(nc,1); for(int i=0;i<rank;i++) isp[pivcol[i]]=1;
  for(int j=0;j<nc;j++) k[j]= isp[j]? fz(): frandr(rg);
  for(int i=rank-1;i>=0;i--){ int c=pivcol[i]; k[c]=dot(M+(size_t)i*nc+c+1,k+c+1,nc-c-1); }
  free(isp);
}
static void kernel_vec(const F*M,int rank,int nc,const int*pivcol,F*k,Rng*rg){
  char*isp=calloc(nc,1); for(int i=0;i<rank;i++) isp[pivcol[i]]=1;
  for(int j=0;j<nc;j++) k[j]= isp[j]? fz(): frandr(rg);
  for(int i=0;i<rank;i++){ F s=fz(); const F*ri=M+(size_t)i*nc; for(int j=0;j<nc;j++) if(!isp[j]) s=fadd(s,fmul(ri[j],k[j])); k[pivcol[i]]=s; }
  free(isp);
}
static int rank_small(F*Mx,int r,int c){   // fraction-free elimination (no inversions); rank only
  int rk=0; for(int col=0;col<c&&rk<r;col++){ int p=-1; for(int i=rk;i<r;i++) if(!fis0(Mx[i*c+col])){p=i;break;} if(p<0)continue;
    if(p!=rk) for(int j=0;j<c;j++){F t=Mx[p*c+j];Mx[p*c+j]=Mx[rk*c+j];Mx[rk*c+j]=t;}
    F pv=Mx[rk*c+col]; for(int i=rk+1;i<r;i++){ F f=Mx[i*c+col]; if(fis0(f))continue; for(int j=col;j<c;j++) Mx[i*c+j]=fadd(fmul(Mx[i*c+j],pv),fmul(f,Mx[rk*c+j])); } rk++; }
  return rk; }
// row ranks of all rows of a tree over T sample messages (msgs[t]: coefficient layout i*lanes+lane)
static void row_ranks(F**msgs,int T,int rowlog,int lanes,int rate,unsigned char*rk){
  size_t ncoef=(size_t)1<<rowlog; int ncos=1<<rate; static F**tw8=0,**tw11=0; F**tw;
  if(rowlog==8){ if(!tw8) tw8=twiddles(8); tw=tw8; } else { if(!tw11) tw11=twiddles(11); tw=tw11; }
  F*blk=aligned_alloc(64,(size_t)T*ncoef*lanes*sizeof(F)); F*Mx=aligned_alloc(64,(size_t)T*lanes*sizeof(F));
  for(int cs=0;cs<ncos;cs++){
    for(int t=0;t<T;t++){ F*b=blk+(size_t)t*ncoef*lanes; memcpy(b,msgs[t],ncoef*lanes*sizeof(F)); evaluate_coset(b,rowlog,lanes,fbits((uint64_t)cs<<rowlog),tw); }
    for(size_t row=0;row<ncoef;row++){ for(int t=0;t<T;t++) memcpy(Mx+(size_t)t*lanes,blk+(size_t)t*ncoef*lanes+row*lanes,lanes*sizeof(F));
      rk[((size_t)cs<<rowlog)+row]=(unsigned char)rank_small(Mx,T,lanes); } }
  free(blk);free(Mx);
}
static int parse_list(const char*s,int*out){ int n=0; if(!s||!*s||!strcmp(s,"-")) return 0; char*d=strdup(s); for(char*t=strtok(d,",");t;t=strtok(NULL,",")){ char*dash=strchr(t,'-'); if(dash){ int a=atoi(t),b=atoi(dash+1); for(int i=a;i<=b;i++) out[n++]=i; } else out[n++]=atoi(t);} free(d); return n; }
static int cmpint(const void*a,const void*b){return *(const int*)a-*(const int*)b;}
static void fill_positions(int count,int npos,int*out,const int*force,int nforce,int lowlim){
  int n=0; for(int i=0;i<nforce&&n<count;i++){ int dup=0; for(int j=0;j<n;j++) if(out[j]==force[i]) dup=1; if(!dup) out[n++]=force[i]; }
  while(n<count){ int p=(int)(rnd64r(&Gp)&(uint64_t)(npos-1)); if(p<lowlim) continue; int dup=0; for(int i=0;i<n;i++) if(out[i]==p)dup=1; if(!dup) out[n++]=p; }
  qsort(out,count,sizeof(int),cmpint);
}
#define NK 252
static int Kidx[NK];
// Spec predictor for all level-1 rows
static void predictor(unsigned char*pred,unsigned char*inspan,int*nq1rank,int*nbrank){
  int nk=0; for(int k=0;k<256;k++) if(k<16||k>=first_block/FL) Kidx[nk++]=k;
  if(nk!=NK){ fprintf(stderr,"K size %d\n",nk); exit(1); }
  F e1[8]; e1[0]=fone(); int n=1; for(int g=0;g<3;g++){ for(int i=0;i<n;i++){ F hi=fmul(e1[i],xs[4+g]); e1[n+i]=hi; e1[i]=fadd(e1[i],hi);} n*=2; }
  if(fis0(e1[0])){ fprintf(stderr,"e1[0]=0\n"); exit(1); }
  F e1i=finv(e1[0]);
  // RREF of c(y)|K, y in Q1
  F*Rq=aligned_alloc(64,(size_t)Q1*NK*sizeof(F)); F full[2048]; int pq[64];
  for(int q=0;q<Q1;q++){ basis_at(8,fbits((uint64_t)idx1[q]),fone(),full); for(int k=0;k<NK;k++) Rq[(size_t)q*NK+k]=full[Kidx[k]]; }
  int rq=rref(Rq,Q1,NK,pq); *nq1rank=rq;
  // abar(p), bbar(P_p)
  F abar[64][7]; F*bb=aligned_alloc(64,(size_t)Q0*NK*sizeof(F));
  for(int p=0;p<Q0;p++){ basis_at(11,fbits((uint64_t)idx0[p]),fone(),full);
    F c=fmul(full[0],e1i); for(int i=1;i<8;i++) abar[p][i-1]=fadd(full[i],fmul(c,e1[i]));
    F*b=bb+(size_t)p*NK; for(int k=0;k<NK;k++) b[k]=full[8*Kidx[k]];
    for(int r=0;r<rq;r++){ F f=b[pq[r]]; if(!fis0(f)) axpy(b,Rq+(size_t)r*NK,f,NK); } }
  // echelon of bbar
  F*Eb=aligned_alloc(64,(size_t)Q0*NK*sizeof(F)); memcpy(Eb,bb,(size_t)Q0*NK*sizeof(F)); int pb[64]; int rb=rref(Eb,Q0,NK,pb); *nbrank=rb;
  // generator matrix G_p = abar(p) (x) bbar(p)
  int W7=7*NK; F*Gm_=aligned_alloc(64,(size_t)(Q0+7)*W7*sizeof(F)); F*Wk=aligned_alloc(64,(size_t)(Q0+7)*W7*sizeof(F));
  for(int p=0;p<Q0;p++) for(int i=0;i<7;i++) for(int k=0;k<NK;k++) Gm_[(size_t)p*W7+i*NK+k]=fmul(abar[p][i],bb[(size_t)p*NK+k]);
  memcpy(Wk,Gm_,(size_t)Q0*W7*sizeof(F)); int r0=rank_small(Wk,Q0,W7);
  // two random vectors h with h.v = 0 for every v in span(c(y)|K, y in Q1) + span(bbar): quick exact-negative test
  F hh[2][NK]; Rng rh; seedr(&rh,0xA11CE5EEDULL);
  { char isp[NK]; memset(isp,0,NK); for(int r=0;r<rq;r++) isp[pq[r]]=1; for(int r=0;r<rb;r++) isp[pb[r]]=1;
    for(int t=0;t<2;t++){ F*h=hh[t]; for(int k=0;k<NK;k++) h[k]= isp[k]? fz(): frandr(&rh);
      for(int r=0;r<rb;r++){ F sm=fz(); const F*row=Eb+(size_t)r*NK; for(int k=0;k<NK;k++) if(!isp[k]) sm=fadd(sm,fmul(row[k],h[k])); h[pb[r]]=sm; }
      for(int r=0;r<rq;r++){ F sm=fz(); const F*row=Rq+(size_t)r*NK; for(int k=0;k<NK;k++) if(k!=pq[r]) sm=fadd(sm,fmul(row[k],h[k])); h[pq[r]]=sm; }
      // self-check: h annihilates every generator
      for(int r=0;r<rq;r++) if(!fis0(dot(Rq+(size_t)r*NK,h,NK))){ fprintf(stderr,"annihilator check failed (Rq)\n"); exit(1); }
      for(int p=0;p<Q0;p++) if(!fis0(dot(bb+(size_t)p*NK,h,NK))){ fprintf(stderr,"annihilator check failed (bb)\n"); exit(1); } } }
  F cx[NK];
  for(int x=0;x<(1<<16);x++){
    basis_at(8,fbits((uint64_t)x),fone(),full); for(int k=0;k<NK;k++) cx[k]=full[Kidx[k]];
    if(!fis0(dot(cx,hh[0],NK)) || !fis0(dot(cx,hh[1],NK))){ pred[x]=7; inspan[x]=0; continue; }   // certainly not in the span
    for(int r=0;r<rq;r++){ F f=cx[pq[r]]; if(!fis0(f)) axpy(cx,Rq+(size_t)r*NK,f,NK); }
    F t[NK]; memcpy(t,cx,sizeof t);
    for(int r=0;r<rb;r++){ F f=t[pb[r]]; if(!fis0(f)) axpy(t,Eb+(size_t)r*NK,f,NK); }
    int nz=0; for(int k=0;k<NK;k++) if(!fis0(t[k])){nz=1;break;}
    if(nz){ pred[x]=7; inspan[x]=0; continue; }
    inspan[x]=1;
    memcpy(Wk,Gm_,(size_t)Q0*W7*sizeof(F));
    for(int i=0;i<7;i++){ F*row=Wk+(size_t)(Q0+i)*W7; for(int j=0;j<W7;j++) row[j]=fz(); memcpy(row+(size_t)i*NK,cx,NK*sizeof(F)); }
    int r1=rank_small(Wk,Q0+7,W7); pred[x]=(unsigned char)(r1-r0);
  }
  free(Rq);free(bb);free(Eb);free(Gm_);free(Wk);
}
static void hist_print(const char*name,const unsigned char*rk,int npos,const char*isopen){
  long h[40]={0}; long ob=0; for(int p=0;p<npos;p++){ if(isopen[p]){ if(rk[p]) ob++; } else h[rk[p]]++; }
  printf("HIST %s:",name); for(int i=0;i<40;i++) if(h[i]) printf(" r%d=%ld",i,h[i]); printf(" | opened_nonzero=%ld\n",ob);
}
int main(int argc,char**argv){
  uint64_t posseed=1,sseed=1; uint64_t pseeds[16]; int nps=0; int f0[512],nf0=0,f1[512],nf1=0; int hi=0; int lvl0=0; int lazyuv=0; F**uvmsg[16]; for(int i=0;i<16;i++) uvmsg[i]=malloc(32*sizeof(F*)); const char*tag="run"; int TK=9; int nopred=0;
  for(int i=1;i<argc;i++){
    if(!strcmp(argv[i],"-cseed")) cseed=strtoull(argv[++i],0,10);
    else if(!strcmp(argv[i],"-qseed")) qseed=strtoull(argv[++i],0,10);
    else if(!strcmp(argv[i],"-sseed")) sseed=strtoull(argv[++i],0,10);
    else if(!strcmp(argv[i],"-posseed")) posseed=strtoull(argv[++i],0,10);
    else if(!strcmp(argv[i],"-pseeds")){ int t[64]; nps=parse_list(argv[++i],t); for(int j=0;j<nps;j++) pseeds[j]=(uint64_t)t[j]; }
    else if(!strcmp(argv[i],"-p0")) nf0=parse_list(argv[++i],f0);
    else if(!strcmp(argv[i],"-p1")) nf1=parse_list(argv[++i],f1);
    else if(!strcmp(argv[i],"-hi")) hi=1;
    else if(!strcmp(argv[i],"-lvl0")) lvl0=1;
    else if(!strcmp(argv[i],"-lazyuv")) lazyuv=1;
    else if(!strcmp(argv[i],"-nopred")) nopred=1;
    else if(!strcmp(argv[i],"-A")) A=atol(argv[++i]);
    else if(!strcmp(argv[i],"-tag")) tag=argv[++i];
    else { fprintf(stderr,"unknown arg %s\n",argv[i]); return 1; }
  }
  basis_init(); layout(); fn=calloc(8192,sizeof(Func));
  seedr(&Gp,posseed); seedr(&Gs,sseed);
  fill_positions(Q0,1<<17,idx0,f0,nf0,hi?4096:0); fill_positions(Q1,1<<16,idx1,f1,nf1,hi?512:0);
  printf("RUN %s cseed=%llu qseed=%llu posseed=%llu A=%ld first_block=%d\n",tag,(unsigned long long)cseed,(unsigned long long)qseed,(unsigned long long)posseed,A,first_block);
  printf("Q0:"); for(int i=0;i<Q0;i++) printf(" %d",idx0[i]); printf("\nQ1:"); for(int i=0;i<Q1;i++) printf(" %d",idx1[i]); printf("\n");
  int NP1=1<<16, NP0=1<<17; char*open1=calloc(NP1,1),*open0=calloc(NP0,1); for(int i=0;i<Q1;i++) open1[idx1[i]]=1; for(int i=0;i<Q0;i++) open0[idx0[i]]=1;
  unsigned char*dnc=malloc(NP1),*dU=malloc(NP1),*pred=malloc(NP1),*insp=calloc(NP1,1),*dUV[16],*dpad[16]; unsigned char*d0U=0,*d0pad[16];
  for(int s=0;s<nps;s++){ dUV[s]=malloc(NP1); dpad[s]=malloc(NP1); d0pad[s]=malloc(NP0); }
  // ---------------- U pass ----------------
  nfn=0; build_view(1); int nT0=nfn;
  int *ncidx=malloc(8192*sizeof(int)),*cidx=malloc(8192*sizeof(int)); int nnc=0,nco=0;
  for(int r=0;r<nT0;r++){ if(iscoef(&fn[r])) cidx[nco++]=r; else ncidx[nnc++]=r; }
  int ncoef0=nco;
  // V coefficient rows for each mixer
  for(int s=0;s<nps;s++){ mixer(pseeds[s]); int base=nfn; build_view(0); int w=base;
    for(int r=base;r<nfn;r++){ if(iscoef(&fn[r])){ Func t=fn[r]; fn[r].w=0; fn[w]=t; snprintf(fn[w].tag,16,"vcoef%d",s); cidx[nco++]=w; w++; } else if(fn[r].w){ free(fn[r].w); fn[r].w=0; } }
    nfn=w; }
  // bq0/bq1 are the same for every build (positions fixed)
TM("build0+vcoef")
  int NSm=nnc+16; int TB=48;
  F*Mn=aligned_alloc(64,(size_t)nnc*NSm*sizeof(F)); F*Mc=aligned_alloc(64,(size_t)nco*NSm*sizeof(F));
  size_t len4=(size_t)N>>L0; F*S4=aligned_alloc(64,(size_t)NSm*len4*sizeof(F)); F*S0=0; if(lvl0) S0=aligned_alloc(64,(size_t)NSm*N*sizeof(F));
  { F*m=aligned_alloc(64,(size_t)N*sizeof(F)); F*fo[16]; for(int f=0;f<=L0+L1;f++) fo[f]=aligned_alloc(64,((size_t)N>>f)*sizeof(F));
    for(int j=0;j<NSm;j++){ for(int i=0;i<N;i++) m[i]=fz(); for(int i=0;i<PADS;i++) m[i]=frandr(&Gs); for(int i=first_block;i<N;i++) m[i]=frandr(&Gs);
      fold_all(m,fo); gather(m); for(int r=0;r<nnc;r++) Mn[(size_t)r*NSm+j]=eval_one(&fn[ncidx[r]],fo); for(int r=0;r<nco;r++) Mc[(size_t)r*NSm+j]=eval_one(&fn[cidx[r]],fo);
      memcpy(S4+(size_t)j*len4,fo[L0],len4*sizeof(F)); if(lvl0) memcpy(S0+(size_t)j*N,m,(size_t)N*sizeof(F)); }
    free(m); for(int f=0;f<=L0+L1;f++) free(fo[f]); }
TM("U eval")
  int*piv=malloc((NSm+1)*sizeof(int)); rref_full=0; int rnc=rref(Mn,nnc,NSm,piv); rref_full=1;
TM("U rref")
  if(NSm-rnc<TB){ fprintf(stderr,"kernel too small\n"); return 1; }
  F*kv=aligned_alloc(64,(size_t)TB*NSm*sizeof(F)); for(int t=0;t<TB;t++) kernel_vec_ech(Mn,rnc,NSm,piv,kv+(size_t)t*NSm,&Gs);
  // coefficient rows on the TB kernel vectors: CK[r][t]
  F*CK=aligned_alloc(64,(size_t)nco*TB*sizeof(F)); for(int r=0;r<nco;r++) for(int t=0;t<TB;t++) CK[(size_t)r*TB+t]=dot(Mc+(size_t)r*NSm,kv+(size_t)t*NSm,NSm);
  // messages (fold 4) of the TB kernel vectors
  F*K4=aligned_alloc(64,(size_t)TB*len4*sizeof(F)); memset(K4,0,(size_t)TB*len4*sizeof(F));
  for(int t=0;t<TB;t++) for(int j=0;j<NSm;j++){ F c=kv[(size_t)t*NSm+j]; if(!fis0(c)) axpy(K4+(size_t)t*len4,S4+(size_t)j*len4,c,(long)len4); }
  F*K0=0; if(lvl0){ K0=aligned_alloc(64,(size_t)TB*N*sizeof(F)); memset(K0,0,(size_t)TB*N*sizeof(F)); for(int t=0;t<TB;t++) for(int j=0;j<NSm;j++){ F c=kv[(size_t)t*NSm+j]; if(!fis0(c)) axpy(K0+(size_t)t*N,S0+(size_t)j*N,c,N); } }
  // set g: -1 nc kernel; 0 T_0; 1+s V_s.  For each: nullspace of the relevant coefficient rows on the TB vectors, TK random combos.
TM("U kernel msgs")
  int rc0=-1; int rcv[16];
  F**msg=malloc(32*sizeof(F*)); for(int t=0;t<32;t++) msg[t]=aligned_alloc(64,len4*sizeof(F));
  F**msg0=malloc(32*sizeof(F*)); if(lvl0) for(int t=0;t<32;t++) msg0[t]=aligned_alloc(64,(size_t)N*sizeof(F));
  for(int g=-1;g<=nps;g++){
    int r_lo= g<=0?0: ncoef0+14*(g-1), nrw= g<0?0: 14;
    // nullspace of CK[r_lo..r_lo+nrw) (nrw x TB): rref a copy
    F*Cc=aligned_alloc(64,(size_t)(nrw?nrw:1)*TB*sizeof(F)); int pc[64]; int rc=0;
    if(nrw){ memcpy(Cc,CK+(size_t)r_lo*TB,(size_t)nrw*TB*sizeof(F)); rc=rref(Cc,nrw,TB,pc); }
    if(g==0) rc0=rc; if(g>0) rcv[g-1]=rc;
    F comb[64];
    int Tg= TK; 
    for(int t=0;t<Tg+(lvl0?8:0);t++){ kernel_vec(Cc,rc,TB,pc,comb,&Gs);
      memset(msg[t],0,len4*sizeof(F)); for(int u=0;u<TB;u++) if(!fis0(comb[u])) axpy(msg[t],K4+(size_t)u*len4,comb[u],(long)len4);
      if(lvl0){ memset(msg0[t],0,(size_t)N*sizeof(F)); for(int u=0;u<TB;u++) if(!fis0(comb[u])) axpy(msg0[t],K0+(size_t)u*N,comb[u],N); } }
    unsigned char*dst= g<0? dnc: g==0? dU: dUV[g-1];
    if(g>=1 && lazyuv){ for(int t=0;t<Tg;t++){ uvmsg[g-1][t]=aligned_alloc(64,len4*sizeof(F)); memcpy(uvmsg[g-1][t],msg[t],len4*sizeof(F)); } }
    else row_ranks(msg,Tg,8,8,RATE1,dst);
    if(lvl0 && g==0){ d0U=malloc(NP0); row_ranks(msg0,Tg+8,11,16,RATE0,d0U); }
    free(Cc);
  }
TM("U row ranks")
  printf("UPASS functionals=%d nc=%d coef0=%d rank_nc=%d sample_dim=%d rank_coef0_mod_nc=%d (K0 %s) dimU_T0=%d",nT0,nnc,ncoef0,rnc,NSm,rc0,rc0==13?"holds":"FAILS",rnc+rc0);
  for(int s=0;s<nps;s++) printf(" | mixer %llu rank_vcoef_mod_nc=%d b=%d",(unsigned long long)pseeds[s],rcv[s],rnc+rcv[s]); printf("\n");
  free(Mn);free(Mc);free(S4);free(kv);free(CK);free(K4); if(lvl0){free(S0);free(K0);}
  // xs is set by build_view; predictor uses xs[4..6]
  int rq=0,rb=0; if(!nopred) predictor(pred,insp,&rq,&rb); else memset(pred,7,NP1);
TM("predictor")
  printf("PRED rank c(y)|K (y in Q1)=%d rank bbar(P)=%d\n",rq,rb);
  // ---------------- pad passes ----------------
  for(int s=0;s<nps;s++){
    free_view(0); mixer(pseeds[s]); build_view(0);
    int nc=PADS; F*M=aligned_alloc(64,(size_t)nfn*nc*sizeof(F)); F*w0=aligned_alloc(64,(size_t)N*sizeof(F));
    for(int r=0;r<nfn;r++){ pullback(&fn[r],w0); F*row=M+(size_t)r*nc; memcpy(row,w0,(size_t)nc*sizeof(F));
      for(int pos=first_block;pos<N;pos++){ F w=w0[pos]; if(!fis0(w)) row[padof[pos]]=fadd(row[padof[pos]],fmul(scale[pos],w)); } }
TM("pad build+pullback")
    int*pv=malloc((nc+1)*sizeof(int)); rref_full=0; int a=rref(M,nfn,nc,pv); rref_full=1;
TM("pad rref")
    int T=lvl0?17:TK; F*k=aligned_alloc(64,(size_t)nc*sizeof(F)); F*m=aligned_alloc(64,(size_t)N*sizeof(F)); F*fo[16]; for(int f=0;f<=L0+L1;f++) fo[f]=aligned_alloc(64,((size_t)N>>f)*sizeof(F));
    int ok=1;
    for(int t=0;t<T;t++){ kernel_vec_ech(M,a,nc,pv,k,&Gs); for(int i=0;i<N;i++) m[i]=fz(); for(int i=0;i<PADS;i++) m[i]=k[i]; for(int pos=first_block;pos<N;pos++) m[pos]=fmul(scale[pos],k[padof[pos]]);
      fold_all(m,fo); if(LG){ free(LG); LG=0; } for(int r=0;r<nfn;r++) if(!fis0(eval_one(&fn[r],fo))) ok=0;
      memcpy(msg[t],fo[L0],len4*sizeof(F)); if(lvl0) memcpy(msg0[t],m,(size_t)N*sizeof(F)); }
    row_ranks(msg,TK,8,8,RATE1,dpad[s]);
    if(lvl0) row_ranks(msg0,T,11,16,RATE0,d0pad[s]);
TM("pad kernel+ranks")
    printf("PADPASS mixer=%llu functionals=%d a=%d kernel=%d selftest=%s\n",(unsigned long long)pseeds[s],nfn,a,nc-a,ok?"ok":"FAILED");
    free(M);free(w0);free(pv);free(k);free(m); for(int f=0;f<=L0+L1;f++) free(fo[f]);
  }
  int uvdone=1;
  if(lazyuv){ int need=0; for(int x=0;x<NP1&&!need;x++){ if(open1[x]) continue; if(dnc[x]!=7||dU[x]!=7||pred[x]!=7) need=1; for(int s=0;s<nps;s++) if(dpad[s][x]!=7) need=1; }
    if(need){ for(int s=0;s<nps;s++) row_ranks(uvmsg[s],TK,8,8,RATE1,dUV[s]); } else { uvdone=0; for(int s=0;s<nps;s++) memset(dUV[s],7,NP1); for(int s=0;s<nps;s++) for(int q=0;q<Q1;q++) dUV[s][idx1[q]]=0; }
    printf("LAZYUV dUV %s\n",uvdone?"computed (some row non-generic)":"NOT computed: every unopened row has dnc = dU = pred = dpad = 7; dUV entries below are placeholders"); }
  // ---------------- report ----------------
  hist_print("dnc",dnc,NP1,open1); hist_print("dU",dU,NP1,open1); hist_print("pred",pred,NP1,open1);
  char nm[32]; for(int s=0;s<nps;s++){ snprintf(nm,32,"dUV%d",s); hist_print(nm,dUV[s],NP1,open1); snprintf(nm,32,"dpad%d",s); hist_print(nm,dpad[s],NP1,open1); }
  if(lvl0){ hist_print("L0dU",d0U,NP0,open0); for(int s=0;s<nps;s++){ snprintf(nm,32,"L0dpad%d",s); hist_print(nm,d0pad[s],NP0,open0); }
    int c=0; for(int p=0;p<NP0&&c<200;p++){ if(open0[p]) continue; int odd= d0U[p]!=16; for(int s=0;s<nps;s++) if(d0pad[s][p]!=16) odd=1; if(odd){ printf("L0ROW %d dU=%d dpad=",p,d0U[p]); for(int s=0;s<nps;s++) printf("%d%s",d0pad[s][p],s+1<nps?",":""); printf("\n"); c++; } } }
  long nrows=0,kxfail=0,predmis=0,hall=0,uvmis=0,inspan_n=0,padabove=0;
  for(int x=0;x<NP1;x++){ if(open1[x]) continue;
    int kx= (rc0+dU[x]-dnc[x]==13); int flag= dnc[x]!=7||dU[x]!=7||pred[x]!=7||insp[x]; int hg=0,um=0,pa=0;
    for(int s=0;s<nps;s++){ if(dpad[s][x]<dU[x]) hg=1; if(dpad[s][x]>dU[x]) pa=1; if(dUV[s][x]!=dU[x]) um=1; if(dpad[s][x]!=7||dUV[s][x]!=7) flag=1; }
    if(!kx) kxfail++; if(pred[x]!=dU[x]) predmis++; if(hg) hall++; if(um) uvmis++; if(insp[x]) inspan_n++; if(pa) padabove++;
    if(flag||!kx){ nrows++; if(nrows<=3000){ printf("ROW %d dnc=%d dU=%d pred=%d inspan=%d Kx=%d dUV=",x,dnc[x],dU[x],pred[x],insp[x],kx);
      for(int s=0;s<nps;s++) printf("%d%s",dUV[s][x],s+1<nps?",":""); printf(" dpad="); for(int s=0;s<nps;s++) printf("%d%s",dpad[s][x],s+1<nps?",":"");
      printf("%s%s%s%s\n",pred[x]!=dU[x]?" PREDMISMATCH":"",hg?" HALLGAP":"",um?" UVDIFF":"",pa?" PADABOVE":""); } } }
  printf("SUMMARY %s nonGenericRows=%ld KxFail=%ld predMismatch=%ld hallGap=%ld UVdiff=%ld padAbove=%ld inspan=%ld K0=%d\n",tag,nrows,kxfail,predmis,hall,uvmis,padabove,inspan_n,rc0==13);
  return 0;
}
