// hall.c -- numerical validation of the two-level "fold-through" reduction (notes/hall-specialize.md).
// Model = scratchpad/la/rank.c (structure-faithful model of pcs/beep/{mod.rs,compact_mask.rs}), with q = 0
// (scale-free view T_0).  For each seed:
//   1. build the mixer (pi, scales);
//   2. build a partial transversal Sigma by the recipe of Theorem A:
//        (i)   all 16 lanes of the pad prefix a < n0             (16*n0 pad coordinates)
//        (ii)  every m1-word (k,l') of the blocks k in K1 covered by one coordinate
//        (iii) at least one covered word in every other nonzero block
//      with distinct clusters (bipartite matching, Kuhn);
//   3. build all view functionals + the lanes of one unopened level-0 row and one unopened level-1 row;
//   4. check the structural claims: lane slices of level-0-type rows span D (dim <= n0), injective on the prefix;
//      block slices of level-1-type rows span D1, injective on K1;
//   5. compare rank on Sigma (coordinates only, no scales) with the pad-rank at random scales.
#include "prelude.h"

static int *padof_; // alias
#define MAXR 1400
static F *V;      // pad pull-back, MAXR x PADS
static F *MS;     // restriction to Sigma, MAXR x nsig
static int nsig=0; static int *sig;  // coordinates of Sigma
static int nrows=0; static char (*rowtag)[24]; static int rowtype[MAXR];
static F xs[32];
static F *sc1,*sc2;
static int n0=62;            // pad prefix length (a < n0), all lanes
static int B1target=96;      // number of mixed blocks in K1
static char *inK1;           // per block
static int nblocks;          // N / FL
// slice bases
static F *Db; static int Dn=0; static int *Dpiv;       // D: vectors of length NA = N/16
static F *D1b; static int D1n=0; static int *D1piv;    // D1: vectors of length NB = N/128, column order = perm
static int NA, NB; static int *perm1; // perm1: column order for D1 (K1 blocks first)
static int lanes0, lanes1;
static long facterr=0;

static int reduce_into(F*basis,int*piv,int*n,int len,const F*vec,const int*order,const char*skip){
  F*v=aligned_alloc(16,len*sizeof(F)); memcpy(v,vec,len*sizeof(F));
  if(skip) for(int c=0;c<len;c++) if(skip[c]) v[c]=fz();
  for(int i=0;i<*n;i++){ F f=v[piv[i]]; if(fis0(f)) continue; F*b=basis+(size_t)i*len; for(int c=0;c<len;c++) v[c]=fadd(v[c],fmul(f,b[c])); }
  int p=-1; for(int oc=0;oc<len;oc++){ int c= order? order[oc]:oc; if(!fis0(v[c])){p=c;break;} }
  if(p<0){ free(v); return 0; }
  F iv=finv(v[p]); F*b=basis+(size_t)(*n)*len; for(int c=0;c<len;c++) b[c]=fmul(v[c],iv);
  // keep reduced form: eliminate new pivot from earlier vectors
  for(int i=0;i<*n;i++){ F*bi=basis+(size_t)i*len; F f=bi[p]; if(fis0(f)) continue; for(int c=0;c<len;c++) bi[c]=fadd(bi[c],fmul(f,b[c])); }
  piv[*n]=p; (*n)++; free(v); return 1;
}
static char *skipA,*skipB;
static F e0tab[64], e1tab[64];

// type: 0 level-0-type functional (on m after nf<=L0 folds... nf<L0 or opened level-0 row), 1 level-1-type (nf>=L0), 2 final
static void add_func(const F*w,int nf,const char*tag,int type){
  size_t len=(size_t)N>>nf; memcpy(sc1,w,len*sizeof(F));
  F*a=sc1,*b=sc2;
  for(int j=nf-1;j>=0;j--){
    if(j==L0-1 && type==1){ // a is the functional on m1 (length NA): take block slices
      for(int lp=0;lp<lanes1;lp++){ F*t=malloc(NB*sizeof(F)); for(int k=0;k<NB;k++) t[k]=a[(size_t)k*lanes1+lp];
        reduce_into(D1b,D1piv,&D1n,NB,t,perm1,skipB); free(t); }
    }
    F x=xs[j], x1=fadd(x,fone());
    for(size_t i=0;i<len;i++){ b[2*i]=fmul(x1,a[i]); b[2*i+1]=fmul(x,a[i]); }
    len*=2; F*t=a;a=b;b=t; }
  if(type==0){
    for(int l=0;l<lanes0;l++){ F*t=malloc(NA*sizeof(F)); for(int i=0;i<NA;i++) t[i]=a[(size_t)i*lanes0+l];
      reduce_into(Db,Dpiv,&Dn,NA,t,NULL,skipA); free(t); }
  }
  if(type==2){ // final word: must be delta_k (x) e1 (x) e0
    int nzblocks=0; for(int k=0;k<NB;k++){ int nz=0; for(int j=0;j<FL;j++) if(!fis0(a[(size_t)k*FL+j])) nz=1; nzblocks+=nz; }
    if(nzblocks!=1) facterr++;
  }
  if(nrows>=MAXR){fprintf(stderr,"too many rows\n");exit(1);}
  F*row=V+(size_t)nrows*PADS;
  for(int j=0;j<PADS;j++) row[j]=a[j];
  for(int pos=first_block;pos<N;pos++) row[padof[pos]]=fadd(row[padof[pos]],fmul(scale[pos],a[pos]));
  F*ms=MS+(size_t)nrows*nsig; for(int c=0;c<nsig;c++) ms[c]=a[sig[c]];
  strncpy(rowtag[nrows],tag,23); rowtype[nrows]=type; nrows++;
}
static void bind_low(F*w,size_t len,F x){ for(size_t i=0;i<len/2;i++) w[i]=fadd(w[2*i],fmul(x,fadd(w[2*i+1],w[2*i]))); }
static int cmpint(const void*a,const void*b){return *(const int*)a-*(const int*)b;}
static int forcelow=0; static int bool0=-1, bool1=-1;
static void positions(int count,int npos,int*out){
  int n=0; if(forcelow){ for(int i=0;i<forcelow&&n<count;i++) out[n++]=i; }
  while(n<count){ int p=(int)(rnd64()&(uint64_t)(npos-1)); int dup=0; for(int i=0;i<n;i++) if(out[i]==p)dup=1; if(!dup) out[n++]=p; }
  qsort(out,count,sizeof(int),cmpint);
}
static int idx0[256], idx1[256];
static int nview=0;

static void build_view(void){
  F*W=aligned_alloc(16,N*sizeof(F)); F*tmp=aligned_alloc(16,N*sizeof(F)); F*dw[16];
  for(int i=0;i<16;i++) dw[i]=aligned_alloc(16,N*sizeof(F));
  for(int i=0;i<N;i++) W[i]=fz();               // q = 0
  // fold challenges are needed up front by add_func (unfolding); draw them all now (independent uniform nonzero)
  for(int i=0;i<L0+L1;i++) xs[i]=frandnz();
  if(bool0>=0) for(int i=0;i<L0;i++) xs[i]= ((bool0>>i)&1)? fone(): fz();
  if(bool1>=0) for(int i=0;i<L1;i++) xs[L0+i]= ((bool1>>i)&1)? fone(): fz();
  { F e[1]; (void)e; }
  for(int s=0;s<2;s++){ F z=frand(); iew(PL,L0,z,tmp); add_func(tmp,0,"bind",0); F g=frand(); for(int i=0;i<N;i++) W[i]=fadd(W[i],fmul(g,tmp[i])); }
  int log=PL, nf=0;
  for(int level=0;level<2;level++){
    int lanes_log= level==0?L0:L1;
    int rowlog=log-lanes_log;
    for(int fold=0;fold<lanes_log;fold++){
      log--; int ns= level==0?NS0[fold]:NS1[fold]; size_t half=(size_t)1<<log;
      for(int s=0;s<ns;s++){ F z=frand();
        if(level==0&&fold==0) iew(log,lanes_log-1,z,dw[s]); else basis_at(log,z,fone(),dw[s]);
        for(int b=0;b<2;b++){ for(size_t a=0;a<half;a++){ tmp[2*a+b]=dw[s][a]; tmp[2*a+1-b]=fz(); } add_func(tmp,nf,"deep",level); }
      }
      for(size_t a=0;a<half;a++){ tmp[2*a]=W[2*a]; tmp[2*a+1]=fz(); } add_func(tmp,nf,"foldc0",level);
      for(size_t a=0;a<half;a++){ F u=fadd(W[2*a],W[2*a+1]); tmp[2*a]=u; tmp[2*a+1]=u; } add_func(tmp,nf,"foldc1",level);
      F x=xs[nf++]; bind_low(W,2*half,x);
      F g=frand(); for(size_t i=0;i<half;i++) W[i]=fmul(g,W[i]);
      for(int s=0;s<ns;s++){ F gs=frand(); for(size_t i=0;i<half;i++) W[i]=fadd(W[i],fmul(gs,dw[s][i])); }
    }
    size_t len=(size_t)1<<log;
    if(level==1){
      for(size_t i=0;i<len;i++){ for(size_t j=0;j<len;j++) tmp[j]=fz(); tmp[i]=fone(); add_func(tmp,nf,"final",2); }
    } else {
      F g=frand(); for(size_t i=0;i<len;i++) W[i]=fmul(g,W[i]);
      for(int s=0;s<NPIN1;s++){ F z=frand(); basis_at(log,z,fone(),tmp); add_func(tmp,nf,"pin1",1); F gs=frand(); for(size_t i=0;i<len;i++) W[i]=fadd(W[i],fmul(gs,tmp[i])); }
    }
    int nq= level==0?Q0:Q1; int rate= level==0?RATE0:RATE1; int npos=1<<(rowlog+rate); int*idx= level==0?idx0:idx1;
    positions(nq,npos,idx);
    int lanes=1<<lanes_log; size_t ncoef=(size_t)1<<rowlog; int nfo=nf-lanes_log; size_t mlen=(size_t)N>>nfo;
    F*bq=aligned_alloc(16,ncoef*sizeof(F));
    for(int q=0;q<nq;q++){
      basis_at(rowlog,fbits((uint64_t)idx[q]),fone(),bq);
      for(int lane=0;lane<lanes;lane++){ for(size_t j=0;j<mlen;j++) tmp[j]=fz(); for(size_t i=0;i<ncoef;i++) tmp[i*lanes+lane]=bq[i]; add_func(tmp,nfo,level==0?"row0":"row1",level); }
      if(level==0){ F gs=frand(); for(size_t i=0;i<ncoef;i++) W[i]=fadd(W[i],fmul(gs,bq[i])); }
    }
    free(bq);
  }
  nview=nrows;
  // lanes of one unopened row per level
  for(int level=0;level<2;level++){
    int lanes_log= level==0?L0:L1; int rowlog= level==0?PL-L0:PL-L0-L1; int rate= level==0?RATE0:RATE1; int*idx= level==0?idx0:idx1; int nq= level==0?Q0:Q1;
    int p; for(;;){ p=(int)(rnd64()&(uint64_t)((1<<(rowlog+rate))-1)); int dup=0; for(int i=0;i<nq;i++) if(idx[i]==p)dup=1; if(!dup)break; }
    int lanes=1<<lanes_log; size_t ncoef=(size_t)1<<rowlog; int nfo= level==0?0:L0; size_t mlen=(size_t)N>>nfo;
    F*bq=aligned_alloc(16,ncoef*sizeof(F)); basis_at(rowlog,fbits((uint64_t)p),fone(),bq);
    for(int lane=0;lane<lanes;lane++){ for(size_t j=0;j<mlen;j++) tmp[j]=fz(); for(size_t i=0;i<ncoef;i++) tmp[i*lanes+lane]=bq[i]; add_func(tmp,nfo,level==0?"X-row0":"X-row1",level); }
    free(bq);
  }
  free(W);free(tmp);for(int i=0;i<16;i++)free(dw[i]);
}

// rank of an r x c matrix (destroyed)
static int rank_mat(F*M,int r,int c){
  int rk=0;
  for(int col=0;col<c&&rk<r;col++){
    int p=-1; for(int i=rk;i<r;i++) if(!fis0(M[(size_t)i*c+col])){p=i;break;}
    if(p<0) continue;
    if(p!=rk) for(int j=0;j<c;j++){F t=M[(size_t)p*c+j];M[(size_t)p*c+j]=M[(size_t)rk*c+j];M[(size_t)rk*c+j]=t;}
    F iv=finv(M[(size_t)rk*c+col]); F*pr=M+(size_t)rk*c;
    #pragma omp parallel for schedule(static)
    for(int i=rk+1;i<r;i++){ F*ri=M+(size_t)i*c; F f=fmul(ri[col],iv); if(fis0(f)) continue; for(int j=col;j<c;j++) ri[j]=fadd(ri[j],fmul(f,pr[j])); }
    rk++;
  }
  return rk;
}

// ---- matching ----
typedef struct { int nc; int *cl; int *co; } Left;
static Left *left; static int nleft=0;
static int *matchR, *matchRc; // pad -> left idx ; and coordinate used
static int *matchL; static int *vis; static int stamp=0;
static int kuhn(int u){
  for(int i=0;i<left[u].nc;i++){ int p=left[u].cl[i]; if(vis[p]==stamp) continue; vis[p]=stamp;
    if(matchR[p]<0 || kuhn(matchR[p])){ matchR[p]=u; matchRc[p]=left[u].co[i]; matchL[u]=p; return 1; } }
  return 0;
}
static int new_left(int k,int lp /* -1 = whole block */){
  Left *L=&left[nleft]; L->cl=malloc(FL*sizeof(int)); L->co=malloc(FL*sizeof(int)); L->nc=0;
  int lo= lp<0? 0: lp*lanes0, hi= lp<0? FL: (lp+1)*lanes0;
  for(int j=lo;j<hi;j++){ int coord=k*FL+j; int cl= coord<PADS? coord: padof[coord]; if(cl<0) continue; if(cl>=lanes0*n0){ L->cl[L->nc]=cl; L->co[L->nc]=coord; L->nc++; } }
  matchL[nleft]=-1; return nleft++;
}
static int nK1=0, matched_ok=1, nfullmixed=0; static int infomode=0, uncov_g=0; static char preK1[4096];
static void build_sigma(void){
  nblocks=N/FL; inK1=calloc(nblocks,1);
  left=malloc(4096*sizeof(Left)); nleft=0; matchR=malloc(PADS*sizeof(int)); matchRc=malloc(PADS*sizeof(int)); matchL=malloc(4096*sizeof(int)); vis=calloc(PADS,sizeof(int));
  for(int p=0;p<PADS;p++){ matchR[p]=-1; matchRc[p]=-1; }
  matched_ok=1; nK1=0; nfullmixed=0;
  int padblocks=PADS/FL; int zb0=PADS/FL, zb1=first_block/FL;
  if(infomode){
    // K1 prescribed (information set of the block-slice space, computed in pass 1)
    for(int k=0;k<nblocks;k++){ if(!preK1[k]) continue; int ok=1;
      for(int lp=0;lp<lanes1;lp++){ int a=k*lanes1+lp; if(a<n0) continue; int u=new_left(k,lp); stamp++; if(!kuhn(u)) ok=0; }
      inK1[k]=1; nK1++; if(k>=zb1) nfullmixed++; if(!ok) matched_ok=0; }
    int uncovered=0;
    for(int k=0;k<nblocks;k++){ if(inK1[k]) continue; if(k>=zb0&&k<zb1) continue; if(k*lanes1<n0) continue; int u=new_left(k,-1); stamp++; if(!kuhn(u)){ uncovered++; matched_ok=0; } }
    uncov_g=uncovered;
  } else {
  // pad blocks: words with a >= n0 need a coordinate; words with a < n0 are covered by the prefix
  for(int k=0;k<padblocks;k++){ int ok=1;
    for(int lp=0;lp<lanes1;lp++){ int a=k*lanes1+lp; if(a<n0) continue; int u=new_left(k,lp); stamp++; if(!kuhn(u)) ok=0; }
    if(ok){ inK1[k]=1; nK1++; } else matched_ok=0; }
  int *sR=malloc(PADS*sizeof(int)), *sRc=malloc(PADS*sizeof(int)), *sL=malloc(4096*sizeof(int));
  for(int k=zb1;k<nblocks && nfullmixed<B1target;k++){
    memcpy(sR,matchR,PADS*sizeof(int)); memcpy(sRc,matchRc,PADS*sizeof(int)); memcpy(sL,matchL,4096*sizeof(int)); int save=nleft; int ok=1;
    for(int lp=0;lp<lanes1&&ok;lp++){ int u=new_left(k,lp); stamp++; if(!kuhn(u)) ok=0; }
    if(ok){ inK1[k]=1; nK1++; nfullmixed++; }
    else { memcpy(matchR,sR,PADS*sizeof(int)); memcpy(matchRc,sRc,PADS*sizeof(int)); memcpy(matchL,sL,4096*sizeof(int)); nleft=save; }
  }
  int uncovered=0;
  for(int k=zb1;k<nblocks;k++){ if(inK1[k]) continue; int u=new_left(k,-1); stamp++; if(!kuhn(u)){ uncovered++; matched_ok=0; } }
  uncov_g=uncovered; free(sR);free(sRc);free(sL);
  }
  int uncovered=uncov_g;
  (void)zb0;
  // Sigma
  sig=malloc(PADS*sizeof(int)); nsig=0;
  for(int j=0;j<lanes0*n0;j++) sig[nsig++]=j;
  int used=0; for(int p=0;p<PADS;p++) if(matchR[p]>=0){ sig[nsig++]=matchRc[p]; used++; }
  printf("  sigma: prefix pads=%d matched coords=%d (spendable pads=%d) |Sigma|=%d  K1 blocks=%d (mixed full=%d) uncovered blocks=%d matching %s\n",
    lanes0*n0,used,PADS-lanes0*n0,nsig,nK1,nfullmixed,uncovered,matched_ok?"ok":"FAILED");
  // sanity: distinct clusters
  char*seen=calloc(PADS,1); int bad=0; for(int c=0;c<nsig;c++){ int co=sig[c]; int cl= co<PADS?co:padof[co]; if(seen[cl]) bad++; seen[cl]=1; } free(seen);
  if(bad) printf("  ERROR: Sigma is not a partial transversal (%d collisions)\n",bad);
}

int main(int argc,char**argv){
  uint64_t seed=1; int trials=1;
  for(int i=1;i<argc;i++){
    if(!strcmp(argv[i],"-seed")) seed=strtoull(argv[++i],0,10);
    else if(!strcmp(argv[i],"-A")) A=atol(argv[++i]);
    else if(!strcmp(argv[i],"-trials")) trials=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-n0")) n0=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-info")) infomode=1;
    else if(!strcmp(argv[i],"-B1")) B1target=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-forcelow")) forcelow=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-bool0")) bool0=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-bool1")) bool1=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-Q0")) Q0=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-Q1")) Q1=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-PL")) PL=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-L1")) L1=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-rates")){ RATE0=atoi(argv[++i]); RATE1=atoi(argv[++i]); }
    else if(!strcmp(argv[i],"-ns0")){ for(int j=0;j<4;j++) NS0[j]=atoi(argv[++i]); }
    else if(!strcmp(argv[i],"-ns1")){ for(int j=0;j<L1;j++) NS1[j]=atoi(argv[++i]); }
    else if(!strcmp(argv[i],"-pads")) PADS=atoi(argv[++i]);
  }
  basis_init(); (void)padof_;
  for(int tr=0;tr<trials;tr++){
    lanes0=1<<L0; lanes1=1<<L1; NA=N>>L0; NB=N>>(L0+L1);
    if(infomode){ // pass 1: compute the block-slice space and its lexicographically first information set
      seedrng(seed+tr); mixer(); lanes0=1<<L0; lanes1=1<<L1; NA=N>>L0; NB=N>>(L0+L1); nsig=0; sig=malloc(sizeof(int)); inK1=calloc(4096,1);
      skipA=calloc(NA,1); for(int a2=PADS/lanes0;a2<first_block/lanes0;a2++) skipA[a2]=1;
      skipB=calloc(NB,1); for(int k=PADS/FL;k<first_block/FL;k++) skipB[k]=1;
      perm1=malloc(NB*sizeof(int)); for(int k=0;k<NB;k++) perm1[k]=k;
      V=aligned_alloc(16,(size_t)MAXR*PADS*sizeof(F)); MS=aligned_alloc(16,16*MAXR); rowtag=malloc(MAXR*24); nrows=0;
      sc1=aligned_alloc(16,N*sizeof(F)); sc2=aligned_alloc(16,N*sizeof(F));
      Db=aligned_alloc(16,(size_t)256*NA*sizeof(F)); Dpiv=malloc(256*sizeof(int)); Dn=0;
      D1b=aligned_alloc(16,(size_t)512*NB*sizeof(F)); D1piv=malloc(512*sizeof(int)); D1n=0;
      build_view();
      for(int i=0;i<Dn;i++) for(int lp=0;lp<lanes1;lp++){ F*t=malloc(NB*sizeof(F)); for(int k=0;k<NB;k++) t[k]=Db[(size_t)i*NA+(size_t)k*lanes1+lp]; reduce_into(D1b,D1piv,&D1n,NB,t,perm1,skipB); free(t); }
      memset(preK1,0,sizeof preK1); for(int i=0;i<D1n;i++) preK1[D1piv[i]]=1;
      printf("pass1: dim of block-slice space=%d ; information set chosen as K1\n",D1n);
      free(V);free(MS);free(rowtag);free(sc1);free(sc2);free(Db);free(Dpiv);free(D1b);free(D1piv);free(padof);free(scale);free(skipA);free(skipB);free(perm1);free(sig);free(inK1);
    }
    seedrng(seed+tr);
    mixer();
    lanes0=1<<L0; lanes1=1<<L1; NA=N>>L0; NB=N>>(L0+L1);
    printf("trial seed=%llu PL=%d A=%ld first_block=%d final_lanes=%d n0=%d\n",(unsigned long long)(seed+tr),PL,A,first_block,FL,n0);
    build_sigma();
    // skip masks for the zero region (not part of U)
    skipA=calloc(NA,1); for(int a=PADS/lanes0;a<first_block/lanes0;a++) skipA[a]=1;
    skipB=calloc(NB,1); for(int k=PADS/FL;k<first_block/FL;k++) skipB[k]=1;
    perm1=malloc(NB*sizeof(int)); { int n=0; for(int k=0;k<NB;k++) if(inK1[k]) perm1[n++]=k; for(int k=0;k<NB;k++) if(!inK1[k]) perm1[n++]=k; }
    V=aligned_alloc(16,(size_t)MAXR*PADS*sizeof(F)); MS=aligned_alloc(16,(size_t)MAXR*nsig*sizeof(F)); rowtag=malloc(MAXR*24); nrows=0;
    sc1=aligned_alloc(16,N*sizeof(F)); sc2=aligned_alloc(16,N*sizeof(F));
    Db=aligned_alloc(16,(size_t)256*NA*sizeof(F)); Dpiv=malloc(256*sizeof(int)); Dn=0;
    D1b=aligned_alloc(16,(size_t)512*NB*sizeof(F)); D1piv=malloc(512*sizeof(int)); D1n=0; facterr=0;
    build_view();
    // D: dimension and injectivity on the prefix
    int Dmaxpiv=0; for(int i=0;i<Dn;i++) if(Dpiv[i]>Dmaxpiv) Dmaxpiv=Dpiv[i];
    printf("  D  (lane slices of level-0-type rows + X-row0): dim=%d, largest pivot index a=%d  => injective on prefix a<%d: %s\n",Dn,Dmaxpiv,n0,(Dmaxpiv<n0)?"yes":"NO");
    // feed block slices of D into D1 (the folds of level-0 combinations)
    int D1own=D1n;
    for(int i=0;i<Dn;i++) for(int lp=0;lp<lanes1;lp++){ F*t=malloc(NB*sizeof(F)); for(int k=0;k<NB;k++) t[k]=Db[(size_t)i*NA+(size_t)k*lanes1+lp]; reduce_into(D1b,D1piv,&D1n,NB,t,perm1,skipB); free(t); }
    int outside=0; for(int i=0;i<D1n;i++) if(!inK1[D1piv[i]]) outside++;
    printf("  D1 (block slices): dim from level-1-type rows=%d, with block slices of D=%d ; pivots outside K1=%d => injective on K1 (|K1|=%d): %s\n",D1own,D1n,outside,nK1,outside==0?"yes":"NO");
    printf("  final rows not of the form delta_k (x) e: %ld\n",facterr);
    // ranks
    int rv=nview, rall=nrows;
    F*c1=aligned_alloc(16,(size_t)rall*nsig*sizeof(F));
    memcpy(c1,MS,(size_t)rv*nsig*sizeof(F)); int rs_view=rank_mat(c1,rv,nsig);
    memcpy(c1,MS,(size_t)rall*nsig*sizeof(F)); int rs_all=rank_mat(c1,rall,nsig);
    free(c1);
    F*c2=aligned_alloc(16,(size_t)rall*PADS*sizeof(F));
    memcpy(c2,V,(size_t)rv*PADS*sizeof(F)); int rp_view=rank_mat(c2,rv,PADS);
    memcpy(c2,V,(size_t)rall*PADS*sizeof(F)); int rp_all=rank_mat(c2,rall,PADS);
    free(c2);
    printf("  rows: view=%d (+%d lanes of unopened rows)\n",rv,rall-rv);
    printf("  rank on Sigma (coordinates only): view=%d view+X=%d | pad-rank at random scales: view=%d view+X=%d  => %s\n",
      rs_view,rs_all,rp_view,rp_all,(rs_view==rp_view&&rs_all==rp_all)?"EQUAL (Sigma is a transversal information set)":"DIFFER");
    printf("  opened level0:"); for(int i=0;i<Q0;i++) printf(" %d",idx0[i]); printf("\n  opened level1:"); for(int i=0;i<Q1;i++) printf(" %d",idx1[i]); printf("\n");
    fflush(stdout);
    free(V);free(MS);free(rowtag);free(sc1);free(sc2);free(Db);free(Dpiv);free(D1b);free(D1piv);free(padof);free(scale);free(skipA);free(skipB);free(perm1);free(sig);free(inK1);
    for(int i=0;i<nleft;i++){free(left[i].cl);free(left[i].co);} free(left);free(matchR);free(matchRc);free(matchL);free(vis);
  }
  return 0;
}
