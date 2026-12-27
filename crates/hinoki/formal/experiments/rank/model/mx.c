// mx.c: the exact GF(2^128) row model of the Hinoki BEEP view (the row builder of
// models/t100/lvl0/rkx.c: same field arithmetic, novel basis, fold tables, weight
// recursion and row table), with every size read from a file and every random draw
// replaced by the public datum of a REAL proof written by the Rust harness
// (formal/experiments/rank, mode=x4-dump): mixer list, packed weights q, the challenge
// log of the verifier replay, the opened positions.
//
// It rebuilds the matrix V G (disclosed elements x pads) and the matrices R_x G of the
// probe rows from the public datum alone and compares them ENTRY BY ENTRY with the
// matrices the harness derived from the executing prover; then compares the ranks
// (view rank a, d_x of every probe row) and prints the level-0 objects of Theorem L0+
// (rank(nc G), coef mod nc, O-route, ranks on U).
//
// build: gcc -O3 -march=native -fopenmp -o mx mx.c      (needs PCLMUL)
// run:   ./mx file.bin [-L] [-seed n]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <immintrin.h>
#include <omp.h>
typedef struct { uint64_t l, h; } F;
static inline F mk(uint64_t l, uint64_t h){ F r={l,h}; return r; }
static inline F add(F a, F b){ return mk(a.l^b.l, a.h^b.h); }
static inline int isz(F a){ return (a.l|a.h)==0; }
static inline int feq(F a, F b){ return a.l==b.l && a.h==b.h; }
static inline void cl(uint64_t a, uint64_t b, uint64_t *lo, uint64_t *hi){
  __m128i r=_mm_clmulepi64_si128(_mm_cvtsi64_si128((long long)a),_mm_cvtsi64_si128((long long)b),0);
  *lo=(uint64_t)_mm_cvtsi128_si64(r); *hi=(uint64_t)_mm_extract_epi64(r,1); }
static inline F mul(F a, F b){            // schoolbook 4 clmul, then fold twice with x^128 = x^7+x^2+x+1
  uint64_t p0l,p0h,p1l,p1h,p2l,p2h,p3l,p3h;
  cl(a.l,b.l,&p0l,&p0h); cl(a.l,b.h,&p1l,&p1h); cl(a.h,b.l,&p2l,&p2h); cl(a.h,b.h,&p3l,&p3h);
  uint64_t w0=p0l, w1=p0h^p1l^p2l, w2=p1h^p2h^p3l, w3=p3h;
  uint64_t tl,th; cl(w3,0x87,&tl,&th); w1^=tl; w2^=th;
  cl(w2,0x87,&tl,&th); w0^=tl; w1^=th;
  return mk(w0,w1); }
static F inv(F a){ F r=mk(1,0), s=a; for(int i=1;i<128;i++){ s=mul(s,s); r=mul(r,s);} return r; }
static uint64_t st=12345;
static uint64_t r64(void){ uint64_t z=(st+=0x9E3779B97F4A7C15ULL); z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL; z=(z^(z>>27))*0x94D049BB133111EBULL; return z^(z>>31); }
#define ML 20
static F nrm[ML], nin[ML];
static void binit(void){ for(int i=0;i<ML;i++){ F v=mk(1ULL<<i,0); for(int j=0;j<i;j++) v=mul(v,add(v,nrm[j])); nrm[i]=v; nin[i]=inv(v);} }
static void bat(int log, F pt, F *o){ o[0]=mk(1,0); size_t len=1; F v=pt;
  for(int i=0;i<log;i++){ F n=mul(v,nin[i]); for(size_t j=0;j<len;j++) o[len+j]=mul(o[j],n); len*=2; v=mul(v,add(v,nrm[i])); } }

static size_t N, PADS; static int nlog, ll0, ll1, FL; static long A; static size_t start_, fb;
static int *padof; static F *sc;
static F *PM; static F *R=NULL; static int nr=0, maxr; static int *tag, *tlane; static int keepR=0;
// tag: 0 nc (level-0 view rows), 1 nc (level-1 opened-row lanes), 4 coef, 5 O_s, 2 probe level 0, 3 probe level 1
static F xs[16]; static int nf=0;
static F *rowbuf;
static void addrow(const F *w, int f, int tg, int ln){
  F eq[512]; eq[0]=mk(1,0); int n=1;
  for(int g=0;g<f;g++){ for(int i=0;i<n;i++){ F hi=mul(eq[i],xs[g]); eq[i]=add(eq[i],hi); eq[n+i]=hi; } n*=2; }
  if(nr>=maxr){fprintf(stderr,"rows\n");exit(1);}
  F *row = keepR ? R+(size_t)nr*N : rowbuf;
  #pragma omp parallel for schedule(static)
  for(size_t j=0;j<N;j++) row[j]=mul(eq[j&(size_t)(n-1)], w[j>>f]);
  F *pm=PM+(size_t)nr*PADS; memcpy(pm,row,PADS*sizeof(F));
  for(size_t pos=fb;pos<N;pos++) if(!isz(row[pos])) pm[padof[pos]]=add(pm[padof[pos]],mul(sc[pos],row[pos]));
  tag[nr]=tg; tlane[nr]=ln; nr++; }
static void bindlow(F *w, size_t len, F x){ for(size_t i=0;i<len/2;i++) w[i]=add(w[2*i],mul(x,add(w[2*i+1],w[2*i]))); }

// rank by row insertion; M is nrow x nc (destroyed). If inc!=NULL, inc[i]=1 when row i is independent of rows < i.
static int rank(F *M, int nrow, size_t nc, char *inc){
  int *pc=malloc(nrow*sizeof(int)), *pr=malloc(nrow*sizeof(int)); int np=0;
  for(int i=0;i<nrow;i++){ F *ri=M+(size_t)i*nc;
    for(int j=0;j<np;j++){ F f=ri[pc[j]]; if(isz(f)) continue; F *pj=M+(size_t)pr[j]*nc; size_t c0=pc[j];
      #pragma omp parallel for schedule(static) if(nc>8000)
      for(size_t c=c0;c<nc;c++) ri[c]=add(ri[c],mul(f,pj[c])); }
    size_t p=0; while(p<nc && isz(ri[p])) p++;
    if(inc) inc[i]=(p<nc);
    if(p==nc) continue;
    F iv=inv(ri[p]); for(size_t c=p;c<nc;c++) ri[c]=mul(ri[c],iv);
    pc[np]=(int)p; pr[np]=i; np++; }
  free(pc); free(pr); return np; }

static FILE *fp;
static uint64_t gu(void){ uint64_t u; if(fread(&u,8,1,fp)!=1){fprintf(stderr,"short file\n");exit(1);} return u; }
static F gf(void){ F f; if(fread(&f,16,1,fp)!=1){fprintf(stderr,"short file\n");exit(1);} return f; }

int main(int argc, char **argv){
  int doL=0, g0z=0; const char *file=NULL;
  for(int i=1;i<argc;i++){ if(!strcmp(argv[i],"-L")) doL=1; else if(!strcmp(argv[i],"-g0z")) g0z=1; else if(!strcmp(argv[i],"-seed")) st=strtoull(argv[++i],0,10); else file=argv[i]; }
  if(!file){ fprintf(stderr,"usage: mx file.bin [-L]\n"); return 1; }
  keepR=doL;
  fp=fopen(file,"rb"); if(!fp){perror(file);return 1;}
  char magic[8]; if(fread(magic,8,1,fp)!=1||memcmp(magic,"HNKX4",5)){fprintf(stderr,"bad magic\n");return 1;}
  nlog=(int)gu(); ll0=(int)gu(); ll1=(int)gu(); A=(long)gu(); PADS=gu(); start_=gu(); fb=gu(); FL=(int)gu();
  size_t npos0=gu(), npos1=gu(); int hp=(int)gu(), lp1=(int)gu(), nfolds=(int)gu(); int fs[16]; for(int i=0;i<nfolds;i++) fs[i]=(int)gu();
  N=(size_t)1<<nlog; binit();
  if(nfolds!=ll0+ll1 || start_!=N-(size_t)A || fb!=start_-start_%FL || FL!=(1<<(ll0+ll1))){fprintf(stderr,"geometry\n");return 1;}
  padof=malloc(N*sizeof(int)); sc=calloc(N,sizeof(F)); for(size_t i=0;i<N;i++) padof[i]=-1;
  size_t nmix=gu(); if(nmix!=N-fb){fprintf(stderr,"mixer length\n");return 1;}
  // the mixer list must be: every position of [first_block, N) once; pad < PADS, pad % FL != pos % FL; distinct pads within a final lane; nonzero scale
  { char *seen=calloc((size_t)PADS*FL,1); int bad=0;
    for(size_t i=0;i<nmix;i++){ size_t pos=gu(), pad=gu(); F s=gf();
      if(pos<fb||pos>=N||padof[pos]>=0||pad>=PADS||(int)(pad%FL)==(int)(pos%FL)||isz(s)||seen[pad*FL+pos%FL]) bad++;
      else { padof[pos]=(int)pad; sc[pos]=s; seen[pad*FL+pos%FL]=1; } }
    printf("mixer: %zu entries, layout rule violations %d\n",nmix,bad); free(seen); if(bad) return 1; }
  F *q=malloc((size_t)A*sizeof(F)); for(long i=0;i<A;i++) q[i]=gf();
  size_t nch=gu(); F *ch=malloc(nch*sizeof(F)); for(size_t i=0;i<nch;i++) ch[i]=gf(); size_t cp=0;
  #define TAKE() (cp<nch? ch[cp++] : (fprintf(stderr,"challenge log too short\n"),exit(1),mk(0,0)))
  int q0n=(int)gu(); int *P0=malloc(q0n*sizeof(int)); for(int i=0;i<q0n;i++) P0[i]=(int)gu();
  int q1n=(int)gu(); int *P1=malloc(q1n*sizeof(int)); for(int i=0;i<q1n;i++) P1[i]=(int)gu();
  size_t nview=gu(); int a_rust=(int)gu();
  F *RM=malloc(nview*PADS*sizeof(F)); if(fread(RM,16,nview*PADS,fp)!=nview*PADS){fprintf(stderr,"short matrix\n");return 1;}
  int lanes0=1<<ll0, lanes1=1<<ll1; int L0=nlog-ll0, L1=nlog-ll0-ll1; size_t n0=(size_t)1<<L0, n1=(size_t)1<<L1;
  int npr[2]; int *prx[2], *prd[2], *prc[2]; F *prm[2];
  for(int lv=0;lv<2;lv++){ int ln= lv?lanes1:lanes0; npr[lv]=(int)gu(); prx[lv]=malloc(npr[lv]*sizeof(int)); prd[lv]=malloc(npr[lv]*sizeof(int)); prc[lv]=malloc(npr[lv]*sizeof(int));
    prm[lv]=malloc((size_t)npr[lv]*ln*PADS*sizeof(F));
    for(int i=0;i<npr[lv];i++){ prx[lv][i]=(int)gu(); prd[lv][i]=(int)gu(); prc[lv][i]=(int)gu(); if(fread(prm[lv]+(size_t)i*ln*PADS,16,(size_t)ln*PADS,fp)!=(size_t)ln*PADS){fprintf(stderr,"short probes\n");return 1;} } }
  fclose(fp);
  printf("file %s\n geometry: N=2^%d lanes %d/%d data_words=%ld pads=%zu start=%zu first_block=%zu final_lanes=%d rows %zu/%zu queries %d/%d header pins %d level-1 pins %d fold samples",file,nlog,lanes0,lanes1,A,PADS,start_,fb,FL,npos0,npos1,q0n,q1n,hp,lp1);
  for(int i=0;i<nfolds;i++) printf(" %d",fs[i]); printf(" challenges %zu\n",nch);

  maxr=(int)nview+16*npr[0]+8*npr[1]+64; tag=malloc(maxr*sizeof(int)); tlane=malloc(maxr*sizeof(int));
  PM=malloc((size_t)maxr*PADS*sizeof(F)); rowbuf=malloc(N*sizeof(F));
  if(keepR){ R=malloc((size_t)maxr*N*sizeof(F)); if(!R){fprintf(stderr,"memory\n");return 1;} }
  F *tmp=malloc(N*sizeof(F)), *t2=malloc(N*sizeof(F)); F *W=calloc(N,sizeof(F)); F *dw[16]; for(int i=0;i<16;i++) dw[i]=malloc(N*sizeof(F));
  F *bq=malloc(N*sizeof(F));
  // extended weights: ext_s(q)[pos]=q on data words, ext_s(q)[pad] = sum scale*q over the data words mixed with that pad
  if(!g0z) for(size_t pos=start_;pos<N;pos++){ F qq=q[pos-start_]; W[pos]=qq; W[padof[pos]]=add(W[padof[pos]],mul(sc[pos],qq)); }
  int chosen=0; static F spt[64]; static int stw[64]; int nsp=0;   // challenge slice points: vector a -> X_{tw*a}(pt)
  #define OROW(vec,len_,f_) do{ for(size_t i_=0;i_<(len_)/2;i_++){ t2[2*i_]=mk(0,0); t2[2*i_+1]=(vec)[2*i_]; } addrow(t2,(f_),5,chosen++); }while(0)
  // header: binding points, then batching scalars gamma[0..hp]
  { F z[8], g[9]; for(int s=0;s<hp;s++) z[s]=TAKE(); for(int s=0;s<=hp;s++) g[s]=TAKE();
    for(size_t i=0;i<N;i++) W[i]=mul(g[0],W[i]);
    for(int s=0;s<hp;s++){ F lp=z[s]; for(int i=0;i<ll0;i++) lp=mul(lp,lp); spt[nsp]=lp; stw[nsp++]=1; bat(L0,lp,bq); F pw=mk(1,0);
      for(int j=0;j<lanes0;j++){ for(size_t i=0;i<n0;i++) tmp[lanes0*i+j]=mul(bq[i],pw); pw=mul(pw,z[s]); }
      addrow(tmp,0,0,0); for(size_t i=0;i<N;i++) W[i]=add(W[i],mul(g[1+s],tmp[i]));
      memcpy(dw[s],tmp,N*sizeof(F)); }
    for(int s=0;s<hp&&s<2;s++) OROW(dw[s],N,0); }
  int nvrows_before_O=0; (void)nvrows_before_O;
  int log=nlog, fold_i=0;
  for(int level=0;level<2;level++){ int ll= level?ll1:ll0;
    for(int fold=0;fold<ll;fold++,fold_i++){ log--; size_t half=(size_t)1<<log; int ns=fs[fold_i]; F zpt[16];
      for(int s=0;s<ns;s++) zpt[s]=TAKE();
      for(int s=0;s<ns;s++){ F z=zpt[s];
        if(level==0){ if(fold==0){ F lp2=z; for(int i=0;i<ll0-1;i++) lp2=mul(lp2,lp2); spt[nsp]=lp2; stw[nsp++]=1; } else { spt[nsp]=z; stw[nsp++]=1<<(ll0-1-fold); } }
        if(level==0&&fold==0){ F lp=z; for(int i=0;i<ll0-1;i++) lp=mul(lp,lp); bat(L0,lp,bq); F pw=mk(1,0); int hl=lanes0/2;
          for(int j=0;j<hl;j++){ for(size_t i=0;i<n0;i++) dw[s][hl*i+j]=mul(bq[i],pw); pw=mul(pw,z); } }
        else bat(log,z,dw[s]);
        for(int b=0;b<2;b++){ for(size_t t=0;t<half;t++){ tmp[2*t+b]=dw[s][t]; tmp[2*t+1-b]=mk(0,0);} addrow(tmp,nf,0,0); } }
      for(size_t t=0;t<half;t++){ tmp[2*t]=W[2*t]; tmp[2*t+1]=mk(0,0);} addrow(tmp,nf,4,0);
      for(size_t t=0;t<half;t++){ F u=add(W[2*t],W[2*t+1]); tmp[2*t]=u; tmp[2*t+1]=u; } addrow(tmp,nf,4,1);
      F x=TAKE(); xs[nf++]=x; bindlow(W,2*half,x);
      F g[17]; for(int s=0;s<=ns;s++) g[s]=TAKE();
      for(size_t i=0;i<half;i++) W[i]=mul(g[0],W[i]);
      for(int s=0;s<ns;s++) for(size_t i=0;i<half;i++) W[i]=add(W[i],mul(g[1+s],dw[s][i]));
      // chosen sources (k0.md 4.2): first two DEEP points of the folds 0..3, first three of fold 4: O_s = <odd m_f, even u_s>
      { int nchs = (nf<=4)?2:((nf==5)?3:0); for(int s=0;s<nchs&&s<ns;s++) OROW(dw[s],half,nf); } }
    size_t len=(size_t)1<<log;
    if(level==1){ for(size_t i=0;i<len;i++){ memset(tmp,0,len*sizeof(F)); tmp[i]=mk(1,0); addrow(tmp,nf,0,0);} 
      for(int qi=0;qi<q1n;qi++){ F be=mk((uint64_t)P1[qi],0); bat(L1,be,bq);
        for(int l=0;l<lanes1;l++){ memset(tmp,0,n0*sizeof(F)); for(size_t k=0;k<n1;k++) tmp[lanes1*k+l]=bq[k]; addrow(tmp,ll0,1,l); } } }
    else { F zp[8]; for(int s=0;s<lp1;s++) zp[s]=TAKE();
      for(int s=0;s<lp1;s++){ bat(log,zp[s],dw[s]); addrow(dw[s],nf,0,0); }
      for(int qi=0;qi<q0n;qi++){ F al=mk((uint64_t)P0[qi],0); bat(L0,al,bq);
        for(int l=0;l<lanes0;l++){ memset(tmp,0,N*sizeof(F)); for(size_t i=0;i<n0;i++) tmp[lanes0*i+l]=bq[i]; addrow(tmp,0,0,0); } }
      F g0=TAKE(); for(size_t i=0;i<len;i++) W[i]=mul(g0,W[i]);
      for(int s=0;s<lp1;s++){ F gs=TAKE(); for(size_t i=0;i<len;i++) W[i]=add(W[i],mul(gs,dw[s][i])); }
      for(int qi=0;qi<q0n;qi++){ F gs=TAKE(); F al=mk((uint64_t)P0[qi],0); bat(L0,al,bq); for(size_t i=0;i<n0;i++) W[i]=add(W[i],mul(gs,bq[i])); } }
  }
  if(cp!=nch){ fprintf(stderr,"challenge log not consumed: %zu of %zu\n",cp,nch); return 1; }
  int nall=nr;
  // view rows in the order of the harness (O rows are not view rows)
  int *vrow=malloc(nall*sizeof(int)); int nv=0, nO=0, *Orow=malloc(64*sizeof(int));
  for(int i=0;i<nall;i++){ if(tag[i]==5) Orow[nO++]=i; else vrow[nv++]=i; }
  printf(" model rows: view %d (harness %zu), O %d\n",nv,nview,nO);
  if((size_t)nv!=nview){ printf("RESULT: row count differs\n"); return 1; }
  size_t bad=0; int badrows=0;
  for(int i=0;i<nv;i++){ F *m=PM+(size_t)vrow[i]*PADS, *h=RM+(size_t)i*PADS; size_t b=0; for(size_t j=0;j<PADS;j++) if(!feq(m[j],h[j])) b++; bad+=b; if(b){ if(badrows<5) printf("  row %d (tag %d) differs in %zu entries\n",i,tag[vrow[i]],b); badrows++; } }
  if(g0z){ printf(" gamma_0 := 0 (the T_0 view of k0.md): the 14 coefficient rows differ from the harness by construction; mismatching rows %d\n",badrows); bad=0; }
  printf(" VIEW MATRIX model vs harness: %d x %zu entries compared, mismatches %zu (rows %d)\n",nv,PADS,bad,badrows);
  // probe rows
  int pstart[2]; size_t pbad=0;
  for(int lv=0;lv<2;lv++){ pstart[lv]=nr; int ln= lv?lanes1:lanes0;
    for(int i=0;i<npr[lv];i++){ F be=mk((uint64_t)prx[lv][i],0);
      if(lv==0){ bat(L0,be,bq); for(int l=0;l<ln;l++){ memset(tmp,0,N*sizeof(F)); for(size_t k=0;k<n0;k++) tmp[ln*k+l]=bq[k]; addrow(tmp,0,2,l);} }
      else { bat(L1,be,bq); for(int l=0;l<ln;l++){ memset(tmp,0,n0*sizeof(F)); for(size_t k=0;k<n1;k++) tmp[ln*k+l]=bq[k]; addrow(tmp,ll0,3,l);} }
      F *m=PM+(size_t)(nr-ln)*PADS, *h=prm[lv]+(size_t)i*ln*PADS; for(size_t j=0;j<(size_t)ln*PADS;j++) if(!feq(m[j],h[j])) pbad++; } }
  printf(" PROBE MATRICES model vs harness: %d level-0 rows x %d lanes, %d level-1 rows x %d lanes, x %zu pads: mismatches %zu\n",npr[0],lanes0,npr[1],lanes1,PADS,pbad);
  // ranks: echelon form of the view on the pads, then every probe row against it
  int n_nc=0,n_co=0; for(int i=0;i<nv;i++){ if(tag[vrow[i]]==4) n_co++; else n_nc++; }
  F *E=malloc((size_t)(nv+64)*PADS*sizeof(F)); char *inc=malloc(nall+64);
  { int m=0; for(int i=0;i<nv;i++) if(tag[vrow[i]]!=4) memcpy(E+(size_t)(m++)*PADS,PM+(size_t)vrow[i]*PADS,PADS*sizeof(F));
    for(int i=0;i<nv;i++) if(tag[vrow[i]]==4) memcpy(E+(size_t)(m++)*PADS,PM+(size_t)vrow[i]*PADS,PADS*sizeof(F)); }
  F *Ework=malloc((size_t)(nv+64)*PADS*sizeof(F)); memcpy(Ework,E,(size_t)nv*PADS*sizeof(F));
  rank(Ework,nv,PADS,inc); int rnc=0, rco=0; for(int i=0;i<nv;i++){ if(i<n_nc) rnc+=inc[i]; else rco+=inc[i]; } int a=rnc+rco;
  printf(" RANKS on the pads: nc rows %d, coef rows %d; rank(nc G)=%d  coef mod nc=%d  a=rank(VG)=%d   harness pad-rank=%d  %s\n",n_nc,n_co,rnc,rco,a,a_rust,a==a_rust?"EQUAL":"DIFFERENT");
  // compact echelon basis (pivot rows only), reused for every probe
  int *pc=malloc(nv*sizeof(int)); F *Bs=malloc((size_t)a*PADS*sizeof(F)); { int k=0; for(int i=0;i<nv;i++) if(inc[i]){ memcpy(Bs+(size_t)k*PADS,Ework+(size_t)i*PADS,PADS*sizeof(F)); size_t p=0; while(isz(Bs[(size_t)k*PADS+p])) p++; pc[k]=(int)p; k++; } }
  int dmis=0; int hist[2][20]; memset(hist,0,sizeof hist); int dmin[2]={99,99};
  for(int lv=0;lv<2;lv++){ int ln= lv?lanes1:lanes0;
    int *dm=malloc(npr[lv]*sizeof(int));
    #pragma omp parallel for schedule(dynamic)
    for(int i=0;i<npr[lv];i++){ F *T=malloc((size_t)ln*PADS*sizeof(F)); memcpy(T,PM+(size_t)(pstart[lv]+i*ln)*PADS,(size_t)ln*PADS*sizeof(F));
      for(int l=0;l<ln;l++){ F *ri=T+(size_t)l*PADS; for(int k=0;k<a;k++){ F f=ri[pc[k]]; if(isz(f)) continue; F *pj=Bs+(size_t)k*PADS; for(size_t c=pc[k];c<PADS;c++) ri[c]=add(ri[c],mul(f,pj[c])); } }
      dm[i]=rank(T,ln,PADS,NULL); free(T); }
    for(int i=0;i<npr[lv];i++){ hist[lv][dm[i]]++; if(dm[i]<dmin[lv]) dmin[lv]=dm[i]; if(dm[i]!=prd[lv][i]){ dmis++; if(dmis<=10) printf("  level %d row %d: model d=%d harness d=%d class=%d\n",lv,prx[lv][i],dm[i],prd[lv][i],prc[lv][i]); } }
    printf(" PROBE d_x level %d (%d rows): model histogram",lv,npr[lv]); for(int d=0;d<20;d++) if(hist[lv][d]) printf(" d=%d:%d",d,hist[lv][d]); printf("\n"); free(dm); }
  printf(" PROBE d_x model vs harness: %d rows compared, mismatches %d\n",npr[0]+npr[1],dmis);
  printf("RESULT %s: view-matrix mismatches %zu, probe-matrix mismatches %zu, a %d/%d, d mismatches %d, min d level0 %d level1 %d\n",(bad==0&&pbad==0&&a==a_rust&&dmis==0)?"AGREE":"DISAGREE",bad,pbad,a,a_rust,dmis,dmin[0],dmin[1]);

  if(doL){ // level-0 objects of Theorem L0+ (t100-lvl0.md): O-route on the pads, ranks on U
    int nx=npr[0]<6?npr[0]:6; int xsel[6]; for(int k=0;k<nx;k++) xsel[k]= k<2? k : (int)((long)(k-1)*(npr[0]-1)/(nx-2));   // rows 0, 1 and four spread over the probe list
    F *T=malloc((size_t)(nall+64)*PADS*sizeof(F));
    #define LOAD(M_,W_,m_,cond_) do{ for(int i_=0;i_<nall;i_++) if(cond_){ memcpy((M_)+(size_t)(m_)*(W_),PMS+(size_t)i_*(W_),(W_)*sizeof(F)); (m_)++; } }while(0)
    F *PMS=PM;
    { int m=0; LOAD(T,PADS,m,(tag[i_]==0||tag[i_]==1)); int c1=m; LOAD(T,PADS,m,tag[i_]==5); rank(T,m,PADS,inc); int r1=0,r2=0; for(int i=0;i<m;i++){ if(i<c1) r1+=inc[i]; else r2+=inc[i]; }
      printf(" L0+ PAD: rank(nc G)=%d  O mod nc=%d (of %d)  a - rank(nc G)=%d\n",r1,r2,nO,a-rnc); }
    for(int xk=0;xk<nx;xk++){ int xi=xsel[xk]; int base=pstart[0]+xi*lanes0;
      int m=0; LOAD(T,PADS,m,(tag[i_]==0||tag[i_]==1)); int c1=m; LOAD(T,PADS,m,tag[i_]==5); int c2=m; for(int l=0;l<lanes0;l++){ memcpy(T+(size_t)m*PADS,PM+(size_t)(base+l)*PADS,PADS*sizeof(F)); m++; }
      rank(T,m,PADS,inc); int r1=0,r2=0,r3=0; for(int i=0;i<m;i++){ if(i<c1) r1+=inc[i]; else if(i<c2) r2+=inc[i]; else r3+=inc[i]; }
      printf(" L0+ PAD x=%d: rank((nc+O)G)=%d+%d ; lanes mod that=%d ; rank((nc+O+lanes x)G)=%d ; a'=a+d=%d ; a' - that=%d\n",prx[0][xi],r1,r2,r3,r1+r2+r3,a+prd[0][xi],a+prd[0][xi]-(r1+r2+r3)); }
    // U coordinates: pads and the mixed region. Column set: all lanes of the words below A0, one random lane of every other word of U.
    int nslice = hp; for(int i=0;i<ll0;i++) nslice+=fs[i]; nslice+=q0n; int A0=nslice+1;
    size_t ncol=0; int *cols=malloc(N*sizeof(int));
    for(size_t aa=0;aa<n0;aa++){ size_t c0=(size_t)lanes0*aa; if(c0>=PADS && c0<fb) continue; if((int)aa<A0) for(int l=0;l<lanes0;l++) cols[ncol++]=(int)(c0+l); else cols[ncol++]=(int)(c0+(r64()&(uint64_t)(lanes0-1))); }
    printf(" L0+ U: slice vectors %d (challenge %d, positional %d), A0=[0,%d), column set %zu of |U|=%zu\n",nslice,nslice-q0n,q0n,A0,ncol,PADS+(N-fb));
    { // condition (A) and E_D(x): the slice vectors on a prefix of words
      if(nsp!=nslice-q0n){ fprintf(stderr,"slice count\n"); return 1; }
      F *SV=malloc((size_t)(nslice+1)*A0*sizeof(F)), *SW=malloc((size_t)(nslice+1)*A0*sizeof(F));
      for(int i=0;i<nsp;i++){ int sh=0; while((1<<sh)<stw[i]) sh++; bat(L0+sh,spt[i],bq); for(int aa=0;aa<A0;aa++) SV[(size_t)i*A0+aa]=bq[(size_t)aa<<sh]; }
      for(int qi=0;qi<q0n;qi++){ bat(L0,mk((uint64_t)P0[qi],0),bq); for(int aa=0;aa<A0;aa++) SV[(size_t)(nsp+qi)*A0+aa]=bq[aa]; }
      F *S2=malloc((size_t)nslice*(A0-1)*sizeof(F)); for(int i=0;i<nslice;i++) for(int aa=0;aa<A0-1;aa++) S2[(size_t)i*(A0-1)+aa]=SV[(size_t)i*A0+aa];
      int rA=rank(S2,nslice,(size_t)(A0-1),NULL); int okD=0;
      for(int xi=0;xi<npr[0];xi++){ memcpy(SW,SV,(size_t)nslice*A0*sizeof(F)); bat(L0,mk((uint64_t)prx[0][xi],0),bq); for(int aa=0;aa<A0;aa++) SW[(size_t)nslice*A0+aa]=bq[aa]; okD+= rank(SW,nslice+1,(size_t)A0,NULL)==nslice+1; }
      printf(" L0+ (A): rank of the %d slice vectors on the words a<%d = %d ; not E_D(x) (rank %d with ev_x on a<%d) for %d of %d probe rows\n",nslice,A0-1,rA,nslice+1,A0,okD,npr[0]); }
    int nuse=pstart[0]+npr[0]*lanes0; F *M=malloc((size_t)nuse*ncol*sizeof(F)); for(int i=0;i<nuse;i++) for(size_t c=0;c<ncol;c++) M[(size_t)i*ncol+c]=R[(size_t)i*N+cols[c]];
    F *T3=malloc((size_t)(nall+64)*ncol*sizeof(F)); PMS=M;
    { int m=0; LOAD(T3,ncol,m,(tag[i_]==0||tag[i_]==1)); int c1=m; LOAD(T3,ncol,m,tag[i_]==5); int c2=m; LOAD(T3,ncol,m,tag[i_]==4); rank(T3,m,ncol,inc); int r1=0,r2=0,r3=0; for(int i=0;i<m;i++){ if(i<c1) r1+=inc[i]; else if(i<c2) r2+=inc[i]; else r3+=inc[i]; }
      printf(" L0+ U: rank_U(nc)>=%d  O mod nc=%d (of %d)  coef mod nc+O=%d ; a=%d <= rank_U(nc)+13: %s\n",r1,r2,nO,r3,a,(a<=r1+13)?"ok":"VIOLATED on this column set"); }
    { int m=0; LOAD(T3,ncol,m,(tag[i_]==0||tag[i_]==1)); int c1=m; LOAD(T3,ncol,m,tag[i_]==4); rank(T3,m,ncol,inc); int r2=0; for(int i=c1;i<m;i++) r2+=inc[i];
      printf(" L0+ U: coef mod nc = %d of 14 %s\n",r2,g0z?"(gamma_0 = 0: this is (K0) when it is 13)":"(actual gamma_0)"); }
    for(int xk=0;xk<nx;xk++){ int xi=xsel[xk]; int base=pstart[0]+xi*lanes0;
      int m=0; LOAD(T3,ncol,m,(tag[i_]==0||tag[i_]==1)); int c1=m; LOAD(T3,ncol,m,tag[i_]==5); int c2=m; for(int l=0;l<lanes0;l++){ memcpy(T3+(size_t)m*ncol,M+(size_t)(base+l)*ncol,ncol*sizeof(F)); m++; }
      rank(T3,m,ncol,inc); int r1=0,r2=0,r3=0; for(int i=0;i<m;i++){ if(i<c1) r1+=inc[i]; else if(i<c2) r2+=inc[i]; else r3+=inc[i]; }
      printf(" L0+ U x=%d: lanes x mod nc+O = %d (16 - dim Lam_x)\n",prx[0][xi],r3); }
  }
  return 0; }
