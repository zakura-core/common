// Rank experiment for the unsalted-leaf entropy condition (*) of Hinoki BEEP + compact mask.
// Structure-faithful model of crates/hinoki/src/pcs/beep/{mod.rs,compact_mask.rs}:
//  - F = GF(2^128) mod x^128+x^7+x^2+x+1, novel basis as in commitment.rs NovelBasis
//  - compact mixer: per final lane partial Fisher-Yates over pads j with j%FL != lane, nonzero scales
//    (randomness from a local PRNG instead of BLAKE2Xs; challenges/positions also from the PRNG)
//  - every clear BEEP disclosure as an F-linear functional on the message, pulled back to the pads.
// Parameters are generic: PL (packed_log), L0 (lanes_log level 0 = 4), L1 (second fold log), rate logs.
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
  F u=_mm_clmulepi64_si128(hi,P,0x01);           // hi.high * 0x87
  lo=_mm_xor_si128(lo,_mm_slli_si128(u,8));
  F h2=_mm_xor_si128(hi,_mm_srli_si128(u,8));    // low 64 bits matter
  F v=_mm_clmulepi64_si128(h2,P,0x00);
  return _mm_xor_si128(lo,v);
}
static F finv(F a){ // a^(2^128-2)
  F r=fone(); F s=a;
  for(int i=1;i<128;i++){ s=fmul(s,s); r=fmul(r,s);} return r;
}
static inline F fbits(uint64_t x){return _mm_set_epi64x(0,(long long)x);}

static uint64_t rs[2];
static uint64_t rnd64(void){ // xoroshiro128+
  uint64_t s0=rs[0],s1=rs[1],r=s0+s1; s1^=s0;
  rs[0]=((s0<<24)|(s0>>40))^s1^(s1<<16); rs[1]=(s1<<37)|(s1>>27); return r; }
static void seedrng(uint64_t s){ rs[0]=s*0x9E3779B97F4A7C15ULL+1; rs[1]=s^0xD1B54A32D192ED03ULL; for(int i=0;i<20;i++)rnd64(); }
static F frand(void){ uint64_t a=rnd64(),b=rnd64(); return _mm_set_epi64x((long long)a,(long long)b); }
static F frandnz(void){ F x; do x=frand(); while(fis0(x)); return x; }

#define MAXLOG 20
static F norm[MAXLOG], ninv[MAXLOG];
static void basis_init(void){
  for(int i=0;i<MAXLOG;i++){ F v=fbits(1ULL<<i); for(int j=0;j<i;j++) v=fmul(v,fadd(v,norm[j])); norm[i]=v; ninv[i]=finv(v);} }
static void basis_at(int log,F point,F w,F*out){
  out[0]=w; F value=point; size_t len=1;
  for(int i=0;i<log;i++){ F n=fmul(value,ninv[i]); for(size_t j=0;j<len;j++) out[len+j]=fmul(out[j],n); len*=2; value=fmul(value,fadd(value,norm[i])); }
}
// interleaved_evaluation_weights(basis, log, lanes_log, z): out[i*lanes+j] = B_i(z^lanes) z^j
static void iew(int log,int lanes_log,F z,F*out){
  int lanes=1<<lanes_log; F lp=z; for(int i=0;i<lanes_log;i++) lp=fmul(lp,lp);
  size_t n=(size_t)1<<(log-lanes_log); F*outer=malloc(n*sizeof(F)); basis_at(log-lanes_log,lp,fone(),outer);
  F pw[64]; F p=fone(); for(int j=0;j<lanes;j++){pw[j]=p;p=fmul(p,z);}
  for(size_t i=0;i<n;i++) for(int j=0;j<lanes;j++) out[i*lanes+j]=fmul(outer[i],pw[j]);
  free(outer);
}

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

static int nocheck=0; static long boolx_; static int smode_,wpre_; static double keep_;
static char *padkill;
static void restrict_scales(void);
// V matrix: rows of functionals on the pads
static F *V; static F *VF=NULL; static int fullmode=0; static int nrows=0, maxrows=0; static char (*rowtag)[24];
static F xs[32]; // fold challenges
static F *sc1,*sc2;
// w: functional on the message after `nf` folds (length N>>nf). Pull back to pads and append.
static void add_func(const F*w,int nf,const char*tag){
  size_t len=(size_t)N>>nf; memcpy(sc1,w,len*sizeof(F));
  F*a=sc1,*b=sc2;
  for(int j=nf-1;j>=0;j--){ F x=xs[j], x1=fadd(x,fone());
    for(size_t i=0;i<len;i++){ b[2*i]=fmul(x1,a[i]); b[2*i+1]=fmul(x,a[i]); }
    len*=2; F*t=a;a=b;b=t; }
  if(nrows>=maxrows){fprintf(stderr,"too many rows\n");exit(1);}
  F*row=V+(size_t)nrows*PADS;
  for(int j=0;j<PADS;j++) row[j]= padkill[j]? fz(): a[j];
  for(int pos=first_block;pos<N;pos++) row[padof[pos]]=fadd(row[padof[pos]],fmul(scale[pos],a[pos]));
  if(fullmode){ F*fr=VF+(size_t)nrows*(PADS+A); memcpy(fr,row,PADS*sizeof(F)); memcpy(fr+PADS,a+start,A*sizeof(F)); }
  strncpy(rowtag[nrows],tag,23); nrows++;
}
static void bind_low(F*w,size_t len,F x){ for(size_t i=0;i<len/2;i++) w[i]=fadd(w[2*i],fmul(x,fadd(w[2*i+1],w[2*i]))); }

static int cmpint(const void*a,const void*b){return *(const int*)a-*(const int*)b;}
static void positions(int count,int npos,int*out,int force0){
  int n=0; if(force0){out[n++]=0; out[n++]=1;}
  while(n<count){ int p=(int)(rnd64()&(uint64_t)(npos-1)); int dup=0; for(int i=0;i<n;i++) if(out[i]==p)dup=1; if(!dup) out[n++]=p; }
  qsort(out,count,sizeof(int),cmpint);
}

static int idx0[256], idx1[256];
static int qmode=0, force0=0; static long boolx=-1; static int g0z=0, smode=0, wpre=0; static double keep=1.0;
static F frg(void){ return g0z? fz(): frand(); }

static void build_view(void){
  F*W=aligned_alloc(16,N*sizeof(F)); F*tmp=aligned_alloc(16,N*sizeof(F)); F*dw[16];
  for(int i=0;i<16;i++) dw[i]=aligned_alloc(16,N*sizeof(F));
  // ext(q)
  for(int i=0;i<N;i++) W[i]=fz();
  for(int pos=start;pos<N;pos++){ F q = qmode==1? fz(): frand(); W[pos]=q; W[padof[pos]]=fadd(W[padof[pos]],fmul(scale[pos],q)); }
  // header binding
  F g0=frg();
  for(int i=0;i<N;i++) W[i]=fmul(g0,W[i]);
  for(int s=0;s<2;s++){ F z=frand(); iew(PL,L0,z,tmp); add_func(tmp,0,"bind"); F g=frand(); for(int i=0;i<N;i++) W[i]=fadd(W[i],fmul(g,tmp[i])); }
  int log=PL, nf=0;
  for(int level=0;level<2;level++){
    int lanes_log= level==0?L0:L1;
    int rowlog=log-lanes_log; // lane polynomial coefficient log at this level
    for(int fold=0;fold<lanes_log;fold++){
      log--; int ns= level==0?NS0[fold]:NS1[fold]; size_t half=(size_t)1<<log;
      for(int s=0;s<ns;s++){ F z=frand();
        if(level==0&&fold==0) iew(log,lanes_log-1,z,dw[s]); else basis_at(log,z,fone(),dw[s]);
        for(int b=0;b<2;b++){ for(size_t a=0;a<half;a++){ tmp[2*a+b]=dw[s][a]; tmp[2*a+1-b]=fz(); } add_func(tmp,nf,"deep"); }
      }
      for(size_t a=0;a<half;a++){ tmp[2*a]=W[2*a]; tmp[2*a+1]=fz(); } add_func(tmp,nf,"foldc0");
      for(size_t a=0;a<half;a++){ F u=fadd(W[2*a],W[2*a+1]); tmp[2*a]=u; tmp[2*a+1]=u; } add_func(tmp,nf,"foldc1");
      F x=frandnz(); if(boolx>=0) x=fbits((boolx>>nf)&1); xs[nf++]=x; bind_low(W,2*half,x);
      F g=frg(); for(size_t i=0;i<half;i++) W[i]=fmul(g,W[i]);
      for(int s=0;s<ns;s++){ F gs=frand(); for(size_t i=0;i<half;i++) W[i]=fadd(W[i],fmul(gs,dw[s][i])); }
    }
    size_t len=(size_t)1<<log;
    if(level==1){ // final message in the clear
      for(size_t i=0;i<len;i++){ for(size_t j=0;j<len;j++) tmp[j]=fz(); tmp[i]=fone(); add_func(tmp,nf,"final"); }
    } else { // pins on the folded message
      F g=frg(); for(size_t i=0;i<len;i++) W[i]=fmul(g,W[i]);
      for(int s=0;s<NPIN1;s++){ F z=frand(); basis_at(log,z,fone(),tmp); add_func(tmp,nf,"pin1"); F gs=frand(); for(size_t i=0;i<len;i++) W[i]=fadd(W[i],fmul(gs,tmp[i])); }
    }
    // queries on this level's oracle (committed before the folds of this level)
    int nq= level==0?Q0:Q1; int rate= level==0?RATE0:RATE1; int npos=1<<(rowlog+rate); int*idx= level==0?idx0:idx1;
    positions(nq,npos,idx,force0);
    int lanes=1<<lanes_log; size_t ncoef=(size_t)1<<rowlog; int nfo=nf-lanes_log; size_t mlen=(size_t)N>>nfo;
    F*bq=aligned_alloc(16,ncoef*sizeof(F));
    for(int q=0;q<nq;q++){
      basis_at(rowlog,fbits((uint64_t)idx[q]),fone(),bq);
      for(int lane=0;lane<lanes;lane++){ for(size_t j=0;j<mlen;j++) tmp[j]=fz(); for(size_t i=0;i<ncoef;i++) tmp[i*lanes+lane]=bq[i]; add_func(tmp,nfo,level==0?"row0":"row1"); }
      if(level==0){ F gs=frand(); // folded query enters the weights on the folded message (length == ncoef)
        for(size_t i=0;i<ncoef;i++) W[i]=fadd(W[i],fmul(gs,bq[i])); }
    }
    free(bq);
  }
  free(W);free(tmp);for(int i=0;i<16;i++)free(dw[i]);
}

// RREF in place; returns rank, pivcol[r]
static int *pivcol;
static int rref(void){
  int r=0; pivcol=malloc(PADS*sizeof(int));
  for(int c=0;c<PADS&&r<nrows;c++){
    int p=-1; for(int i=r;i<nrows;i++) if(!fis0(V[(size_t)i*PADS+c])){p=i;break;}
    if(p<0) continue;
    if(p!=r){ for(int j=0;j<PADS;j++){F t=V[(size_t)p*PADS+j];V[(size_t)p*PADS+j]=V[(size_t)r*PADS+j];V[(size_t)r*PADS+j]=t;} }
    F iv=finv(V[(size_t)r*PADS+c]); F*pr=V+(size_t)r*PADS; for(int j=c;j<PADS;j++) pr[j]=fmul(pr[j],iv);
    #pragma omp parallel for schedule(static)
    for(int i=0;i<nrows;i++){ if(i==r) continue; F*ri=V+(size_t)i*PADS; F f=ri[c]; if(fis0(f)) continue; for(int j=c;j<PADS;j++) ri[j]=fadd(ri[j],fmul(f,pr[j])); }
    pivcol[r++]=c;
  }
  return r;
}
static void kernel_vec(int rank,F*k){
  char*isp=calloc(PADS,1); for(int i=0;i<rank;i++) isp[pivcol[i]]=1;
  for(int j=0;j<PADS;j++) k[j]= isp[j]? fz(): frand();
  for(int i=0;i<rank;i++){ F s=fz(); F*ri=V+(size_t)i*PADS; for(int j=0;j<PADS;j++) if(!isp[j]) s=fadd(s,fmul(ri[j],k[j])); k[pivcol[i]]=s; }
  free(isp);
}
static int rank_small(F*M,int r,int c){ // M r x c, destroys
  int rk=0; for(int col=0;col<c&&rk<r;col++){ int p=-1; for(int i=rk;i<r;i++) if(!fis0(M[i*c+col])){p=i;break;} if(p<0)continue;
    if(p!=rk) for(int j=0;j<c;j++){F t=M[p*c+j];M[p*c+j]=M[rk*c+j];M[rk*c+j]=t;}
    F iv=finv(M[rk*c+col]); for(int i=rk+1;i<r;i++){ F f=fmul(M[i*c+col],iv); if(fis0(f))continue; for(int j=col;j<c;j++) M[i*c+j]=fadd(M[i*c+j],fmul(f,M[rk*c+j])); } rk++; }
  return rk; }


static void diagnose(void){
  size_t C=PADS+A; int *pc=malloc(nrows*sizeof(int)); int *pr=malloc(nrows*sizeof(int)); int np=0; int padrank=0,drank=0,zero=0;
  for(int i=0;i<nrows;i++){
    F*ri=VF+(size_t)i*C; F*f=malloc(np*sizeof(F)); int any=0;
    for(int j=0;j<np;j++){ f[j]=ri[pc[j]]; if(!fis0(f[j])) any=1; }
    if(any){
      #pragma omp parallel for schedule(static)
      for(size_t c=0;c<C;c++){ F s=ri[c]; for(int j=0;j<np;j++) s=fadd(s,fmul(f[j],VF[(size_t)pr[j]*C+c])); ri[c]=s; }
    }
    free(f);
    long piv=-1; for(size_t c=0;c<C;c++) if(!fis0(ri[c])){piv=(long)c;break;}
    if(piv<0){ zero++; printf("  dep: row %d (%s) is identically dependent on earlier rows (pads and data)\n",i,rowtag[i]); continue; }
    if(piv>=PADS){ drank++; printf("  PADFREE: row %d (%s) reduces to a pad-free functional with nonzero data part (first data index %ld of %ld)\n",i,rowtag[i],piv-PADS,A); }
    else padrank++;
    F iv=finv(ri[piv]);
    #pragma omp parallel for schedule(static)
    for(size_t c=0;c<C;c++) ri[c]=fmul(ri[c],iv);
    #pragma omp parallel for schedule(dynamic,8)
    for(int j=0;j<np;j++){ F*rj=VF+(size_t)pr[j]*C; F g=rj[piv]; if(fis0(g)) continue; for(size_t c=0;c<C;c++) rj[c]=fadd(rj[c],fmul(g,ri[c])); }
    pc[np]=(int)piv; pr[np]=i; np++;
  }
  printf("  diagnose: rows=%d pad-rank=%d pad-free-with-data=%d identically-dependent=%d\n",nrows,padrank,drank,zero);
  free(pc);free(pr);
}
static int rowcmp_len;
static int rowcmp(const void*a,const void*b){return memcmp(a,b,rowcmp_len);}

// evaluate all rows of the code with message msg (len lanes<<rowlog), at all npos positions, for T messages.
// returns histogram of rank over T (dimension lower bound), counts zero rows among unopened, and duplicate rows for message 0.
static void check_level(F**msgs,int T,int rowlog,int lanes,int rate,const int*opened,int nopen,const char*name,int maxrk){
  int npos=1<<(rowlog+rate); size_t ncoef=(size_t)1<<rowlog;
  long hist[40]={0}; long openzero=0, opennz=0;
  char*isopen=calloc(npos,1); for(int i=0;i<nopen;i++) isopen[opened[i]]=1;
  F*rows0=aligned_alloc(16,(size_t)npos*lanes*sizeof(F));
  int *minlist=malloc(64*sizeof(int)); int nmin=0;
  #pragma omp parallel
  {
    F*buf=aligned_alloc(16,ncoef*sizeof(F)); F*M=aligned_alloc(16,(size_t)T*lanes*sizeof(F)); long h[40]={0}; long oz=0,onz=0;
    #pragma omp for schedule(dynamic,256)
    for(int p=0;p<npos;p++){
      F t[MAXLOG]; F value=fbits((uint64_t)p); for(int i=0;i<rowlog;i++){ t[i]=fmul(value,ninv[i]); value=fmul(value,fadd(value,norm[i])); }
      for(int m=0;m<T;m++) for(int lane=0;lane<lanes;lane++){
        size_t len=ncoef; const F*src=msgs[m];
        // first contraction reads the interleaved message
        for(size_t i=0;i<len/2;i++) buf[i]=fadd(src[(2*i)*lanes+lane],fmul(t[0],src[(2*i+1)*lanes+lane]));
        len/=2;
        for(int j=1;j<rowlog;j++){ for(size_t i=0;i<len/2;i++) buf[i]=fadd(buf[2*i],fmul(t[j],buf[2*i+1])); len/=2; }
        M[m*lanes+lane]=buf[0];
        if(m==0) rows0[(size_t)p*lanes+lane]=buf[0];
      }
      int rk=rank_small(M,T,lanes);
      if(isopen[p]){ if(rk==0) oz++; else onz++; }
      else { h[rk]++; if(rk<maxrk){
        #pragma omp critical
        { if(nmin<64) minlist[nmin++]=p; } } }
    }
    #pragma omp critical
    { for(int i=0;i<40;i++) hist[i]+=h[i]; openzero+=oz; opennz+=onz; }
    free(buf);free(M);
  }
  printf("  %s: positions=%d opened=%d (opened rows zero on kernel: %ld, nonzero: %ld)\n",name,npos,nopen,openzero,opennz);
  printf("  %s: unopened rows by rank of [R_x G k_1..k_%d] :",name,T);
  for(int i=0;i<=T&&i<=lanes;i++) printf(" rk%d=%ld",i,hist[i]); printf("\n");
  if(nmin){ printf("  %s: sample unopened positions below rank %d:",name,maxrk); for(int i=0;i<nmin&&i<20;i++) printf(" %d",minlist[i]); printf("\n"); }
  // duplicates among all rows for kernel vector 0
  rowcmp_len=lanes*sizeof(F); qsort(rows0,npos,rowcmp_len,rowcmp); long dup=0;
  for(int p=1;p<npos;p++) if(memcmp(rows0+(size_t)p*lanes,rows0+(size_t)(p-1)*lanes,rowcmp_len)==0) dup++;
  printf("  %s: equal adjacent pairs after sorting difference rows (opened rows are all zero, expect %d): %ld\n",name,nopen-1,dup);
  free(rows0);free(isopen);free(minlist);
}

// smode 1: mixed coords outside level-0 lane mu0 get scale 0 (other lanes live on their pads only)
// smode 2: as 1, and pad coordinate (i,mu), mu!=mu0, is deleted unless i<wpre (prefix window); deleted = column removed
// smode 3: as 2, and lane-mu0 mixed coords whose pad lies in a kept window get scale 0 (clusters reserved for the windows)
static void restrict_scales(void){
  padkill=calloc(PADS,1); if(!smode) return; int LA=1<<L0; int mu0=(int)(boolx&(LA-1));
  for(int pos=first_block;pos<N;pos++){ if(pos%LA!=mu0) scale[pos]=fz(); }
  if(smode==2||smode==3) for(int j=0;j<PADS;j++){ int mu=j%LA,i=j/LA; if(mu!=mu0 && i>=wpre) padkill[j]=1; }
  if(smode==6){ int w[4]; const char*nm[4]={"W0","W1","W2","W3"}; for(int g=0;g<4;g++) w[g]=atoi(getenv(nm[g]));
    for(int j=0;j<PADS;j++){ int mu=j%LA,i=j/LA; if(mu==mu0) continue; int d=mu^mu0, g=0; while(!((d>>g)&1)) g++; if(i>=w[g]) padkill[j]=1; } return; }
  if(smode==4){ for(int j=0;j<PADS;j++){ int mu=j%LA; padkill[j]= (mu!=mu0 && (double)(rnd64()>>11)/9007199254740992.0 >= keep); } return; }
  if(smode==5){ // lane mu0: only final lane lam0 and a fraction keep of the other lane-mu0 mixed coords stay; other lanes: pads not hit by kept lane-mu0 coords
    int lam0=(int)(boolx&(FL-1)); for(int pos=first_block;pos<N;pos++){ if(pos%LA==mu0 && pos%FL!=lam0 && (double)(rnd64()>>11)/9007199254740992.0 >= keep) scale[pos]=fz(); }
    for(int pos=first_block;pos<N;pos++) if(!fis0(scale[pos])) padkill[padof[pos]]=1;
    return; }
  if(smode==3) for(int pos=first_block;pos<N;pos++){ int j=padof[pos]; if(j%LA!=mu0 && !padkill[j]) scale[pos]=fz(); }
}
int main(int argc,char**argv){
  uint64_t seed=1; int T0=2,T1=8; int trials=1;
  for(int i=1;i<argc;i++){
    if(!strcmp(argv[i],"-seed")) seed=strtoull(argv[++i],0,10);
    else if(!strcmp(argv[i],"-A")) A=atol(argv[++i]);
    else if(!strcmp(argv[i],"-T0")) T0=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-T1")) T1=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-trials")) trials=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-q0")) qmode=1;
    else if(!strcmp(argv[i],"-full")) fullmode=1;
    else if(!strcmp(argv[i],"-force0")) force0=1;
    else if(!strcmp(argv[i],"-Q0")) Q0=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-Q1")) Q1=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-profile16")){ PL=16;L0=4;L1=4;RATE0=6;RATE1=7; }
    else if(!strcmp(argv[i],"-PL")) PL=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-L1")) L1=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-rates")){ RATE0=atoi(argv[++i]); RATE1=atoi(argv[++i]); }
    else if(!strcmp(argv[i],"-ns0")){ for(int j=0;j<4;j++) NS0[j]=atoi(argv[++i]); }
    else if(!strcmp(argv[i],"-ns1")){ for(int j=0;j<L1;j++) NS1[j]=atoi(argv[++i]); }
    else if(!strcmp(argv[i],"-pads")) PADS=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-boolx")) boolx=atol(argv[++i]);
    else if(!strcmp(argv[i],"-g0z")) g0z=1;
    else if(!strcmp(argv[i],"-nocheck")) nocheck=1;
    else if(!strcmp(argv[i],"-smode")) smode=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-wpre")) wpre=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-keep")) keep=atof(argv[++i]);
  }
  basis_init();
  for(int tr=0;tr<trials;tr++){
    seedrng(seed+tr);
    mixer(); restrict_scales();
    maxrows=4096; nrows=0; V=aligned_alloc(16,(size_t)maxrows*PADS*sizeof(F)); rowtag=malloc(maxrows*24);
    sc1=aligned_alloc(16,N*sizeof(F)); sc2=aligned_alloc(16,N*sizeof(F));
    if(fullmode) VF=aligned_alloc(16,(size_t)1400*(PADS+A)*sizeof(F));
    build_view();
    if(fullmode){ int nview=nrows; F*tmp=aligned_alloc(16,N*sizeof(F));
      // extra probes: functionals of a few UNOPENED rows; reported as dep (view-computable), PADFREE (bad middle case) or silent (hidden)
      for(int lvl=0;lvl<2;lvl++){ int rowlog= lvl==0?PL-L0:PL-L0-L1; int lanes= lvl==0?1<<L0:1<<L1; int rate=lvl==0?RATE0:RATE1; int*idx=lvl==0?idx0:idx1; int nq=lvl==0?Q0:Q1;
        size_t ncoef=(size_t)1<<rowlog; F*bq=aligned_alloc(16,ncoef*sizeof(F)); int nfo= lvl==0?0:L0; size_t mlen=(size_t)N>>nfo;
        for(int e=0;e<3;e++){ int p; for(;;){ p=(int)(rnd64()&(uint64_t)((1<<(rowlog+rate))-1)); int dup=0; for(int i=0;i<nq;i++) if(idx[i]==p)dup=1; if(!dup)break; }
          basis_at(rowlog,fbits((uint64_t)p),fone(),bq);
          for(int lane=0;lane<lanes;lane++){ for(size_t j=0;j<mlen;j++) tmp[j]=fz(); for(size_t i=0;i<ncoef;i++) tmp[i*lanes+lane]=bq[i]; add_func(tmp,nfo,lvl==0?"PROBE-row0":"PROBE-row1"); } }
        free(bq); }
      free(tmp); printf("  (probe rows start at row %d; 3 unopened rows per level, %d+%d functionals)\n",nview,3<<L0,3<<L1);
      diagnose(); free(VF); nrows=nview; }
    int rows=nrows; int rank=rref();
    int FLn=1<<(PL-L0-L1);
    int expect=rows-Q1-1; // identically dependent: one lane per level-1 opened row, and <weights,final>=claim
    printf("trial seed=%llu PL=%d A=%ld first_block=%d start=%d final_lanes=%d final_words=%d | view rows=%d rank=%d (rows minus identical dependencies=%d) kernel dim=%d\n",
      (unsigned long long)(seed+tr),PL,A,first_block,start,FL,FLn,rows,rank,expect,PADS-rank);
    printf("  opened level0:"); for(int i=0;i<Q0;i++) printf(" %d",idx0[i]); printf("\n  opened level1:"); for(int i=0;i<Q1;i++) printf(" %d",idx1[i]); printf("\n");
    fflush(stdout); if(nocheck){ free(V); continue; }
    int T=T0>T1?T0:T1; F**m0=malloc(T*sizeof(F*)), **m1=malloc(T*sizeof(F*)); F*k=aligned_alloc(16,PADS*sizeof(F));
    int ok=1;
    for(int t=0;t<T;t++){
      kernel_vec(rank,k); m0[t]=aligned_alloc(16,N*sizeof(F)); m1[t]=aligned_alloc(16,N*sizeof(F));
      for(int i=0;i<N;i++) m0[t][i]=fz(); for(int j=0;j<PADS;j++) m0[t][j]= padkill[j]? fz(): k[j];
      for(int pos=first_block;pos<N;pos++) m0[t][pos]=fmul(scale[pos],k[padof[pos]]);
      memcpy(m1[t],m0[t],N*sizeof(F)); size_t len=N;
      for(int f=0;f<L0;f++){ bind_low(m1[t],len,xs[f]); len/=2; }
      // self-test: full fold must vanish (final message is in the view)
      F*m2=aligned_alloc(16,len*sizeof(F)); memcpy(m2,m1[t],len*sizeof(F)); size_t l2=len; for(int f=0;f<L1;f++){ bind_low(m2,l2,xs[L0+f]); l2/=2; }
      for(size_t i=0;i<l2;i++) if(!fis0(m2[i])) ok=0; free(m2);
      int nz=0; for(size_t i=0;i<len;i++) if(!fis0(m1[t][i])) nz++;
      if(t==0) printf("  kernel vector 0: nonzero words in folded difference message m1: %d of %zu\n",nz,len);
    }
    printf("  self-test (final message vanishes on kernel vectors): %s\n",ok?"ok":"FAILED");
    check_level(m0,T0,PL-L0,1<<L0,RATE0,idx0,Q0,"level0",T0<(1<<L0)-1?T0:(1<<L0)-1);
    check_level(m1,T1,PL-L0-L1,1<<L1,RATE1,idx1,Q1,"level1",T1<(1<<L1)-1?T1:(1<<L1)-1);
    fflush(stdout);
    for(int t=0;t<T;t++){free(m0[t]);free(m1[t]);} free(m0);free(m1);free(k);free(V);free(rowtag);free(sc1);free(sc2);free(padof);free(scale);free(pivcol);
  }
  return 0;
}
