// exc.c: exceptional-set experiments for the Hinoki BEEP view (structure-faithful model, cf. review-attack/rank3.c).
//  - F = GF(2^128) mod x^128+x^7+x^2+x+1, novel basis as in commitment.rs NovelBasis
//  - compact mixer as in compact_mask.rs (local PRNG instead of the XOF)
//  - every clear BEEP disclosure as an F-linear functional on the message (mod.rs prove_or_verify)
// New here: forced position lists for both trees; two "spaces":
//    -space pad : messages G k (the real question: d_x)
//    -space U   : arbitrary masked messages (zero block = 0): identities on the message space, r_x
//  rows of both trees are evaluated at ALL positions with an additive FFT (port of evaluate_coset).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <wmmintrin.h>
#include <emmintrin.h>
#include <smmintrin.h>
#include <omp.h>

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

typedef struct { uint64_t s[2]; } Rng;
static uint64_t rnd64r(Rng*r){ uint64_t s0=r->s[0],s1=r->s[1],x=s0+s1; s1^=s0;
  r->s[0]=((s0<<24)|(s0>>40))^s1^(s1<<16); r->s[1]=(s1<<37)|(s1>>27); return x; }
static void seedr(Rng*r,uint64_t s){ r->s[0]=s*0x9E3779B97F4A7C15ULL+1; r->s[1]=s^0xD1B54A32D192ED03ULL; for(int i=0;i<20;i++)rnd64r(r); }
static Rng G;
static uint64_t rnd64(void){return rnd64r(&G);}
static F frandr(Rng*r){ uint64_t a=rnd64r(r),b=rnd64r(r); return _mm_set_epi64x((long long)a,(long long)b); }
static F frand(void){ return frandr(&G); }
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
  size_t n=(size_t)1<<(log-lanes_log); F*outer=malloc(n*sizeof(F)); basis_at(log-lanes_log,lp,fone(),outer);
  F pw[64]; F p=fone(); for(int j=0;j<lanes;j++){pw[j]=p;p=fmul(p,z);}
  for(size_t i=0;i<n;i++) for(int j=0;j<lanes;j++) out[i*lanes+j]=fmul(outer[i],pw[j]);
  free(outer);
}
// additive FFT: values[i*lanes+lane] = coefficient i of lane; after: values[row*lanes+lane] = lane poly at offset+row
static void evaluate_coset(F*values,int log,int lanes,F offset,F**tw){
  F shifts[MAXLOG]; for(int i=0;i<log;i++){ shifts[i]=fmul(offset,ninv[i]); offset=fmul(offset,fadd(offset,norm[i])); }
  for(int i=log-1;i>=0;i--){ size_t bw=(size_t)lanes<<(i+1); size_t nb=((size_t)lanes<<log)/bw;
    for(size_t k=0;k<nb;k++){ F t=fadd(tw[i][k],shifts[i]); F*lo=values+k*bw,*hi=lo+bw/2;
      for(size_t j=0;j<bw/2;j++){ lo[j]=fadd(lo[j],fmul(hi[j],t)); hi[j]=fadd(hi[j],lo[j]); } } }
}
static F** twiddles(int log){ F**tw=malloc(log*sizeof(F*));
  for(int i=0;i<log;i++){ size_t n=(size_t)1<<(log-i-1); tw[i]=aligned_alloc(16,(n<1?1:n)*sizeof(F)*1); tw[i][0]=fz(); size_t len=1;
    for(int bit=i+1;bit<log;bit++){ F d=subspace(i,fbits(1ULL<<bit)); for(size_t j=0;j<len;j++) tw[i][len+j]=fadd(tw[i][j],d); len*=2; } }
  return tw; }

// ---- parameters ----
static int PL=15,L0=4,L1=3,RATE0=6,RATE1=8,Q0=37,Q1=28,PADS=2048;
static int NS0[8]={6,6,5,5}, NS1[8]={5,5,5}, NPIN1=2;
static long A=30100;
static int N,FL,first_block,start;
static int *padof; static F *scale;

static void mixer(void){
  N=1<<PL; FL=1<<(L0+L1); start=N-A; first_block=start-start%FL;
  if(first_block<PADS){fprintf(stderr,"layout invalid\n");exit(1);}
  padof=malloc(N*sizeof(int)); scale=aligned_alloc(16,N*sizeof(F));
  for(int i=0;i<N;i++){padof[i]=-1;scale[i]=fz();}
  int *avail=malloc(PADS*sizeof(int));
  for(int lane=0;lane<FL;lane++){
    int na=0; for(int i=0;i<PADS;i++) if(i%FL!=lane) avail[na++]=i;
    int i=0;
    for(int pos=first_block+lane;pos<N;pos+=FL,i++){
      int rem=na-i; if(rem<=0){fprintf(stderr,"out of pads\n");exit(1);}
      int j=i+(int)(rnd64()%(uint64_t)rem); int t=avail[i];avail[i]=avail[j];avail[j]=t;
      padof[pos]=avail[i]; scale[pos]=frandnz();
    }
  }
  free(avail);
}

// ---- functionals in native form ----
// kind 0: dense vector w on the message after nf folds; kind 1: opened row lane (level,qindex,lane); kind 2: final word k
typedef struct { int kind,nf,a,b,c; F*w; char tag[16]; int grp; } Func;
static Func *fn; static int nfn=0;
static F xs[32];
static F *bq0,*bq1; // basis vectors of opened positions
static int idx0[512], idx1[512];
static int force0[512],nforce0=0,force1[512],nforce1=0; static int hi_only=0;
static int qmode=0;
static char droptags[16][16]; static int ndrop=0; static char onlytags[16][16]; static int nonly=0;
static int keep(const char*tag){
  for(int i=0;i<ndrop;i++) if(!strcmp(droptags[i],tag)) return 0;
  if(nonly){ for(int i=0;i<nonly;i++) if(!strcmp(onlytags[i],tag)) return 1; return 0; }
  return 1; }
static void add_dense(const F*w,int nf,const char*tag){ if(!keep(tag)) return; size_t len=(size_t)N>>nf; Func*f=&fn[nfn++]; f->kind=0; f->nf=nf; f->w=aligned_alloc(16,len*sizeof(F)); memcpy(f->w,w,len*sizeof(F)); strncpy(f->tag,tag,15); }
static void add_row(int level,int q,int lane,const char*tag){ if(!keep(tag)) return; Func*f=&fn[nfn++]; f->kind=1; f->a=level; f->b=q; f->c=lane; f->nf= level==0?0:L0; strncpy(f->tag,tag,15); }
static void add_final(int k){ if(!keep("final")) return; Func*f=&fn[nfn++]; f->kind=2; f->a=k; f->nf=L0+L1; strncpy(f->tag,"final",15); }
static void bind_low(F*w,size_t len,F x){ for(size_t i=0;i<len/2;i++) w[i]=fadd(w[2*i],fmul(x,fadd(w[2*i+1],w[2*i]))); }
static int cmpint(const void*a,const void*b){return *(const int*)a-*(const int*)b;}
static void positions(int count,int npos,int*out,const int*force,int nforce,int lowlim){
  int n=0; for(int i=0;i<nforce&&n<count;i++) out[n++]=force[i];
  while(n<count){ int p=(int)(rnd64()&(uint64_t)(npos-1)); if(hi_only && p<lowlim) continue; int dup=0; for(int i=0;i<n;i++) if(out[i]==p)dup=1; if(!dup) out[n++]=p; }
  qsort(out,count,sizeof(int),cmpint);
}
static void build_view(void){
  F*W=aligned_alloc(16,N*sizeof(F)); F*tmp=aligned_alloc(16,N*sizeof(F)); F*dw[16];
  for(int i=0;i<16;i++) dw[i]=aligned_alloc(16,N*sizeof(F));
  for(int i=0;i<N;i++) W[i]=fz();
  for(int pos=start;pos<N;pos++){ F q = qmode==1? fz(): frand(); W[pos]=q; W[padof[pos]]=fadd(W[padof[pos]],fmul(scale[pos],q)); }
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
        for(int b=0;b<2;b++){ for(size_t a=0;a<half;a++){ tmp[2*a+b]=dw[s][a]; tmp[2*a+1-b]=fz(); } add_dense(tmp,nf,tg); }
      }
      snprintf(tg,16,"coef%d",nf);
      for(size_t a=0;a<half;a++){ tmp[2*a]=W[2*a]; tmp[2*a+1]=fz(); } add_dense(tmp,nf,tg);
      for(size_t a=0;a<half;a++){ F u=fadd(W[2*a],W[2*a+1]); tmp[2*a]=u; tmp[2*a+1]=u; } add_dense(tmp,nf,tg);
      F x=frandnz(); xs[nf++]=x; bind_low(W,2*half,x);
      F g=frand(); for(size_t i=0;i<half;i++) W[i]=fmul(g,W[i]);
      for(int s=0;s<ns;s++){ F gs=frand(); for(size_t i=0;i<half;i++) W[i]=fadd(W[i],fmul(gs,dw[s][i])); }
    }
    size_t len=(size_t)1<<log;
    if(level==1){ for(size_t i=0;i<len;i++) add_final((int)i); }
    else { F g=frand(); for(size_t i=0;i<len;i++) W[i]=fmul(g,W[i]);
      for(int s=0;s<NPIN1;s++){ F z=frand(); basis_at(log,z,fone(),tmp); add_dense(tmp,nf,"pin1"); F gs=frand(); for(size_t i=0;i<len;i++) W[i]=fadd(W[i],fmul(gs,tmp[i])); } }
    int nq= level==0?Q0:Q1; int rate= level==0?RATE0:RATE1; int npos=1<<(rowlog+rate); int*idx= level==0?idx0:idx1;
    positions(nq,npos,idx,level==0?force0:force1,level==0?nforce0:nforce1,level==0?(PADS/ (1<<L0)) * 2 * (1<<L1) /* 2048*... */: 512);
    int lanes=1<<lanes_log; size_t ncoef=(size_t)1<<rowlog;
    F*bq=aligned_alloc(16,(size_t)nq*ncoef*sizeof(F)); if(level==0) bq0=bq; else bq1=bq;
    for(int q=0;q<nq;q++){
      basis_at(rowlog,fbits((uint64_t)idx[q]),fone(),bq+(size_t)q*ncoef);
      for(int lane=0;lane<lanes;lane++) add_row(level,q,lane,level==0?"row0":"row1");
      if(level==0){ F gs=frand(); for(size_t i=0;i<ncoef;i++) W[i]=fadd(W[i],fmul(gs,bq[(size_t)q*ncoef+i])); }
    }
  }
  free(W);free(tmp);for(int i=0;i<16;i++)free(dw[i]);
}
// evaluate all functionals on message m (len N); out[nfn]. scratch: fo[8] folded copies
static void eval_all(const F*m,F*out,F**fo){
  int nfo=L0+L1; memcpy(fo[0],m,(size_t)N*sizeof(F));
  for(int f=0;f<nfo;f++){ size_t len=(size_t)N>>f; const F*w=fo[f]; F*o=fo[f+1]; F x=xs[f]; for(size_t i=0;i<len/2;i++) o[i]=fadd(w[2*i],fmul(x,fadd(w[2*i+1],w[2*i]))); }
  for(int r=0;r<nfn;r++){ Func*f=&fn[r]; F s=fz();
    if(f->kind==0){ size_t len=(size_t)N>>f->nf; const F*v=fo[f->nf]; const F*w=f->w; for(size_t i=0;i<len;i++) s=fadd(s,fmul(w[i],v[i])); }
    else if(f->kind==1){ if(f->a==0){ size_t nc=(size_t)1<<(PL-L0); int lanes=1<<L0; const F*b=bq0+(size_t)f->b*nc; const F*v=fo[0]; for(size_t i=0;i<nc;i++) s=fadd(s,fmul(b[i],v[i*lanes+f->c])); }
      else { size_t nc=(size_t)1<<(PL-L0-L1); int lanes=1<<L1; const F*b=bq1+(size_t)f->b*nc; const F*v=fo[L0]; for(size_t i=0;i<nc;i++) s=fadd(s,fmul(b[i],v[i*lanes+f->c])); } }
    else s=fo[nfo][f->a];
    out[r]=s; }
}
// space: 0 pad (basis message j = G e_j), 1 U (random masked message, regenerable from seed)
static int space=0, NS; static uint64_t useed=777;
static void basis_message(int j,F*m){
  for(int i=0;i<N;i++) m[i]=fz();
  if(space==0){ m[j]=fone(); for(int pos=first_block;pos<N;pos++) if(padof[pos]==j) m[pos]=scale[pos]; }
  else { Rng r; seedr(&r,useed*1000003ULL+(uint64_t)j); for(int i=0;i<PADS;i++) m[i]=frandr(&r); for(int i=first_block;i<N;i++) m[i]=frandr(&r); }
}
static F *M; static int *pivcol; static int nr;
static int rref(int nrows,int nc){
  int r=0; pivcol=malloc((nc+1)*sizeof(int));
  for(int c=0;c<nc&&r<nrows;c++){
    int p=-1; for(int i=r;i<nrows;i++) if(!fis0(M[(size_t)i*nc+c])){p=i;break;}
    if(p<0) continue;
    if(p!=r){ for(int j=0;j<nc;j++){F t=M[(size_t)p*nc+j];M[(size_t)p*nc+j]=M[(size_t)r*nc+j];M[(size_t)r*nc+j]=t;} }
    F iv=finv(M[(size_t)r*nc+c]); F*pr=M+(size_t)r*nc; for(int j=c;j<nc;j++) pr[j]=fmul(pr[j],iv);
    #pragma omp parallel for schedule(static)
    for(int i=0;i<nrows;i++){ if(i==r) continue; F*ri=M+(size_t)i*nc; F f=ri[c]; if(fis0(f)) continue; for(int j=c;j<nc;j++) ri[j]=fadd(ri[j],fmul(f,pr[j])); }
    pivcol[r++]=c;
  }
  return r;
}
static void kernel_vec(int rank,int nc,F*k){
  char*isp=calloc(nc,1); for(int i=0;i<rank;i++) isp[pivcol[i]]=1;
  for(int j=0;j<nc;j++) k[j]= isp[j]? fz(): frand();
  for(int i=0;i<rank;i++){ F s=fz(); F*ri=M+(size_t)i*nc; for(int j=0;j<nc;j++) if(!isp[j]) s=fadd(s,fmul(ri[j],k[j])); k[pivcol[i]]=s; }
  free(isp);
}
static int rank_small(F*Mx,int r,int c){
  int rk=0; for(int col=0;col<c&&rk<r;col++){ int p=-1; for(int i=rk;i<r;i++) if(!fis0(Mx[i*c+col])){p=i;break;} if(p<0)continue;
    if(p!=rk) for(int j=0;j<c;j++){F t=Mx[p*c+j];Mx[p*c+j]=Mx[rk*c+j];Mx[rk*c+j]=t;}
    F iv=finv(Mx[rk*c+col]); for(int i=rk+1;i<r;i++){ F f=fmul(Mx[i*c+col],iv); if(fis0(f))continue; for(int j=col;j<c;j++) Mx[i*c+j]=fadd(Mx[i*c+j],fmul(f,Mx[rk*c+j])); } rk++; }
  return rk; }
static int listmax=400;
static void check_level(F**msgs,int T,int rowlog,int lanes,int rate,const int*opened,int nopen,const char*name,int maxrk){
  int npos=1<<(rowlog+rate); size_t ncoef=(size_t)1<<rowlog; int ncos=1<<rate;
  long hist[40]={0}; long openbad=0; unsigned char*rk=malloc(npos);
  F**tw=twiddles(rowlog);
  #pragma omp parallel
  { F*blk=aligned_alloc(16,(size_t)T*ncoef*lanes*sizeof(F)); F*Mx=aligned_alloc(16,(size_t)T*lanes*sizeof(F));
    #pragma omp for schedule(dynamic,1)
    for(int cs=0;cs<ncos;cs++){
      for(int t=0;t<T;t++){ F*b=blk+(size_t)t*ncoef*lanes; memcpy(b,msgs[t],ncoef*lanes*sizeof(F)); evaluate_coset(b,rowlog,lanes,fbits((uint64_t)cs<<rowlog),tw); }
      for(size_t row=0;row<ncoef;row++){ for(int t=0;t<T;t++) memcpy(Mx+(size_t)t*lanes,blk+(size_t)t*ncoef*lanes+row*lanes,lanes*sizeof(F));
        rk[((size_t)cs<<rowlog)+row]=(unsigned char)rank_small(Mx,T,lanes); } }
    free(blk);free(Mx); }
  char*isopen=calloc(npos,1); for(int i=0;i<nopen;i++) isopen[opened[i]]=1;
  for(int p=0;p<npos;p++){ if(isopen[p]){ if(rk[p]) openbad++; } else hist[rk[p]]++; }
  printf("  %s: unopened=%d rank histogram:",name,npos-nopen); for(int i=0;i<=lanes;i++) if(hist[i]) printf(" r%d=%ld",i,hist[i]); printf(" | opened rows nonzero on kernel: %ld\n",openbad);
  int cnt=0; printf("  %s: unopened rows below %d:",name,maxrk);
  for(int p=0;p<npos&&cnt<listmax;p++) if(!isopen[p]&&rk[p]<maxrk){ printf(" %d:%d",p,rk[p]); cnt++; }
  printf("\n"); free(rk); free(isopen);
}
static int parse_list(const char*s,int*out){ int n=0; if(!s||!*s||!strcmp(s,"-")) return 0; char*d=strdup(s); for(char*t=strtok(d,",");t;t=strtok(NULL,",")){ char*dash=strchr(t,'-'); if(dash){ int a=atoi(t),b=atoi(dash+1); for(int i=a;i<=b;i++) out[n++]=i; } else out[n++]=atoi(t);} free(d); return n; }

int main(int argc,char**argv){
  uint64_t seed=1; int T0=17,T1=8; int trials=1; int rows_eval=1; int extra=60;
  for(int i=1;i<argc;i++){
    if(!strcmp(argv[i],"-seed")) seed=strtoull(argv[++i],0,10);
    else if(!strcmp(argv[i],"-A")) A=atol(argv[++i]);
    else if(!strcmp(argv[i],"-T0")) T0=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-T1")) T1=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-trials")) trials=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-q0")) qmode=1;
    else if(!strcmp(argv[i],"-space")) space= !strcmp(argv[++i],"U");
    else if(!strcmp(argv[i],"-p0")) nforce0=parse_list(argv[++i],force0);
    else if(!strcmp(argv[i],"-p1")) nforce1=parse_list(argv[++i],force1);
    else if(!strcmp(argv[i],"-hi")) hi_only=1;
    else if(!strcmp(argv[i],"-norows")) rows_eval=0;
    else if(!strcmp(argv[i],"-drop")) strncpy(droptags[ndrop++],argv[++i],15);
    else if(!strcmp(argv[i],"-only")) strncpy(onlytags[nonly++],argv[++i],15);
    else if(!strcmp(argv[i],"-Q0")) Q0=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-Q1")) Q1=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-list")) listmax=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-extra")) extra=atoi(argv[++i]);
    else { fprintf(stderr,"unknown arg %s\n",argv[i]); return 1; }
  }
  basis_init();
  for(int tr=0;tr<trials;tr++){
    seedr(&G,seed+tr); useed=seed+tr+12345;
    mixer(); nfn=0; fn=calloc(4096,sizeof(Func));
    build_view();
    int lanes0=1<<L0, lanes1=1<<L1;
    NS = space==0? PADS : nfn+extra;
    M=aligned_alloc(16,(size_t)nfn*NS*sizeof(F));
    #pragma omp parallel
    { F*m=aligned_alloc(16,(size_t)N*sizeof(F)); F*out=aligned_alloc(16,(size_t)nfn*sizeof(F)); F*fo[16]; for(int f=0;f<=L0+L1;f++) fo[f]=aligned_alloc(16,((size_t)N>>f)*sizeof(F));
      #pragma omp for schedule(dynamic,8)
      for(int j=0;j<NS;j++){ basis_message(j,m); eval_all(m,out,fo); for(int r=0;r<nfn;r++) M[(size_t)r*NS+j]=out[r]; }
      free(m);free(out); for(int f=0;f<=L0+L1;f++) free(fo[f]); }
    int cnt[64]={0}; const char*names[64]; int nn=0;
    for(int r=0;r<nfn;r++){ int k=-1; for(int i=0;i<nn;i++) if(!strcmp(names[i],fn[r].tag)) k=i; if(k<0){k=nn; names[nn++]=fn[r].tag;} cnt[k]++; }
    int rank=rref(nfn,NS);
    int Z=(first_block-PADS)/FL; int occ=(N-first_block)/FL;
    printf("trial seed=%llu space=%s A=%ld first_block=%d occupied_blocks=%d zero_final_words=%d | functionals=%d rank=%d dim-of-sample-space=%d kernel=%d | generic-identity prediction rank=%d\n",
      (unsigned long long)(seed+tr),space?"U":"pad",A,first_block,occ,Z,nfn,rank,NS,NS-rank, nfn-Q1-Z-NS1[L1-1]-(space?0:1));
    printf("  rows by tag:"); for(int i=0;i<nn;i++) printf(" %s=%d",names[i],cnt[i]); printf("\n");
    printf("  opened level0:"); for(int i=0;i<Q0;i++) printf(" %d",idx0[i]); printf("\n  opened level1:"); for(int i=0;i<Q1;i++) printf(" %d",idx1[i]); printf("\n");
    if(rows_eval && NS-rank>0){
      int T=T0>T1?T0:T1; if(T>NS-rank) T=NS-rank; if(T0>T)T0=T; if(T1>T)T1=T;
      F**m0=malloc(T*sizeof(F*)), **m1=malloc(T*sizeof(F*)); F*k=aligned_alloc(16,(size_t)NS*T*sizeof(F));
      for(int t=0;t<T;t++){ kernel_vec(rank,NS,k+(size_t)t*NS); m0[t]=aligned_alloc(16,(size_t)N*sizeof(F)); m1[t]=aligned_alloc(16,(size_t)N*sizeof(F)); for(int i=0;i<N;i++) m0[t][i]=fz(); }
      #pragma omp parallel
      { F*m=aligned_alloc(16,(size_t)N*sizeof(F));
        #pragma omp for schedule(dynamic,8)
        for(int j=0;j<NS;j++){ int any=0; for(int t=0;t<T;t++) if(!fis0(k[(size_t)t*NS+j])) any=1; if(!any) continue; basis_message(j,m);
          #pragma omp critical
          { for(int t=0;t<T;t++){ F c=k[(size_t)t*NS+j]; if(fis0(c)) continue; for(int i=0;i<N;i++) if(!fis0(m[i])) m0[t][i]=fadd(m0[t][i],fmul(c,m[i])); } } }
        free(m); }
      int ok=1; F*out=aligned_alloc(16,(size_t)nfn*sizeof(F)); F*fo[16]; for(int f=0;f<=L0+L1;f++) fo[f]=aligned_alloc(16,((size_t)N>>f)*sizeof(F));
      for(int t=0;t<T;t++){ eval_all(m0[t],out,fo); for(int r=0;r<nfn;r++) if(!fis0(out[r])) ok=0; memcpy(m1[t],fo[L0],((size_t)N>>L0)*sizeof(F)); }
      printf("  self-test (all view functionals vanish on kernel messages): %s\n",ok?"ok":"FAILED");
      { // free dimensions of the folded messages m^(f), f=L0..L0+L1-1, over the kernel samples (capped at T)
        printf("  rank of folded kernel messages over %d samples:",T);
        for(int f=L0;f<L0+L1;f++){ size_t len=(size_t)N>>f; F*X=aligned_alloc(16,(size_t)T*len*sizeof(F));
          for(int t=0;t<T;t++){ eval_all(m0[t],out,fo); memcpy(X+(size_t)t*len,fo[f],len*sizeof(F)); }
          printf(" m^(%d):%d",f,rank_small(X,T,(int)len)); free(X); }
        printf("\n"); }
      check_level(m0,T0,PL-L0,lanes0,RATE0,idx0,Q0,"level0",T0<lanes0?T0:lanes0);
      check_level(m1,T1,PL-L0-L1,lanes1,RATE1,idx1,Q1,"level1",T1<lanes1-1?T1:lanes1-1);
      for(int t=0;t<T;t++){free(m0[t]);free(m1[t]);} free(m0);free(m1);free(k);free(out);
    }
    fflush(stdout);
    free(M); free(pivcol); free(padof); free(scale);
  }
  return 0;
}
