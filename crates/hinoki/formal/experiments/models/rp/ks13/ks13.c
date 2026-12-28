// ks13.c: own exact model, key-switch authorization geometry (N = 2^13 packed words, 3,692 data words,
// PAD_WORDS = 3072, profile 4-7~12-11, recursive_k 3): the scale-free space T = span(nc) + span(O_s) on U,
// its word-level reduction, and rank(T G) under the ideal law of rule P_80.  Shares no code with geo.c/mx.c/force.c.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <wmmintrin.h>
#include <smmintrin.h>
typedef uint64_t u64;
typedef struct { u64 lo, hi; } F;
static inline F Z0(void){F r={0,0};return r;}
static inline F ONE(void){F r={1,0};return r;}
static inline F fb(u64 x){F r={x,0};return r;}
static inline F add(F a,F b){F r={a.lo^b.lo,a.hi^b.hi};return r;}
static inline int is0(F a){return (a.lo|a.hi)==0;}
static inline int eq(F a,F b){return a.lo==b.lo&&a.hi==b.hi;}
// x^128 = x^7+x^2+x+1
static inline F mul(F a,F b){
  __m128i A=_mm_set_epi64x((long long)a.hi,(long long)a.lo),B=_mm_set_epi64x((long long)b.hi,(long long)b.lo);
  __m128i ll=_mm_clmulepi64_si128(A,B,0x00),hh=_mm_clmulepi64_si128(A,B,0x11);
  __m128i m1=_mm_clmulepi64_si128(A,B,0x01),m2=_mm_clmulepi64_si128(A,B,0x10);
  __m128i mid=_mm_xor_si128(m1,m2);
  u64 d0=(u64)_mm_extract_epi64(ll,0),d1=(u64)_mm_extract_epi64(ll,1)^(u64)_mm_extract_epi64(mid,0);
  u64 d2=(u64)_mm_extract_epi64(hh,0)^(u64)_mm_extract_epi64(mid,1),d3=(u64)_mm_extract_epi64(hh,1);
  // fold d3 then d2: w*x^128 = w*0x87
  __m128i R=_mm_set_epi64x(0,0x87);
  __m128i t3=_mm_clmulepi64_si128(_mm_set_epi64x(0,(long long)d3),R,0x00); // affects d1,d2
  d1^=(u64)_mm_extract_epi64(t3,0); d2^=(u64)_mm_extract_epi64(t3,1);
  __m128i t2=_mm_clmulepi64_si128(_mm_set_epi64x(0,(long long)d2),R,0x00); // affects d0,d1
  d0^=(u64)_mm_extract_epi64(t2,0); d1^=(u64)_mm_extract_epi64(t2,1);
  F r={d0,d1};return r;}
static F mul_ref(F a,F b){F r=Z0();for(int i=0;i<128;i++){u64 bit=i<64?(b.lo>>i)&1:(b.hi>>(i-64))&1;if(bit)r=add(r,a);
  u64 c=a.hi>>63;a.hi=(a.hi<<1)|(a.lo>>63);a.lo=(a.lo<<1)^(c?0x87:0);}return r;}
static F inv(F a){F r=ONE(),s=mul(a,a);for(int i=1;i<128;i++){r=mul(r,s);s=mul(s,s);}return r;}
static u64 rs_;static u64 rnd(void){u64 z=(rs_+=0x9E3779B97F4A7C15ULL);z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
static F frand(void){F r;r.lo=rnd();r.hi=rnd();return r;}
static F frand_nz(void){F r;do r=frand();while(is0(r));return r;}
static F frand_gen(void){F r;F one=ONE();do r=frand();while(is0(r)||eq(r,one));return r;}

#define LOGN 13
#define NN 8192
#define NB 64
#define PADS 3072
#define KB 35
#define FIRST (KB*128)
#define NU (PADS+NN-FIRST)   /* 6784 */
#define NWU (NU/16)          /* 424 */
#define Q0 58
#define Q1 33
#define NS 5
static F nrm[LOGN],ninv[LOGN];
static void basis_init(void){for(int i=0;i<LOGN;i++){F v=fb(1ULL<<i);for(int j=0;j<i;j++)v=mul(v,add(v,nrm[j]));nrm[i]=v;ninv[i]=inv(v);}}
static void svals(F z,F*S){F v=z;for(int i=0;i<LOGN;i++){S[i]=mul(v,ninv[i]);v=mul(v,add(v,nrm[i]));}}
static F X(const F*S,int n){F r=ONE();for(int b=0;n>>b;b++)if((n>>b)&1)r=mul(r,S[b]);return r;}

typedef struct{int fin;int k0;F L[16],Lp[8],bk[NB];} Row;
static Row *rows;static int nr;static Row O[13];static int nO;
static Row W[512];static int nW;       // word-level generators (L ignored)
static Row TG_[16];static int nT;      // word-level targets
static F xf[7],eps[7][2],e0[16],e1[8],zh[2],pts[7][NS],pin1[2];
static int pos0[Q0],pos1[Q1];
static F eqf(int f,int j){F r=ONE();for(int g=0;g<f;g++)r=mul(r,eps[g][(j>>g)&1]);return r;}
static F eqp(int g,int j){F r=ONE();for(int h=0;h<g;h++)r=mul(r,eps[4+h][(j>>h)&1]);return r;}
static F fpw(F z,int e){F r=ONE();while(e--)r=mul(r,z);return r;}
static void setbk(Row*r,const F*S,int sh){for(int k=0;k<NB;k++)r->bk[k]=X(S,k<<sh);}
static int wbig=0;
static void build(void){
  F S[LOGN];nr=0;nO=0;nW=0;nT=0;
  for(int g=0;g<7;g++){eps[g][0]=add(ONE(),xf[g]);eps[g][1]=xf[g];}
  for(int l=0;l<16;l++)e0[l]=eqf(4,l);for(int l=0;l<8;l++)e1[l]=eqp(3,l);
  // header pins: weight z^l X_a(z^16)
  for(int p=0;p<2;p++){F z=zh[p],ze=z;for(int i=0;i<4;i++)ze=mul(ze,ze);svals(ze,S);
    Row*r=&rows[nr++];memset(r,0,sizeof*r);for(int l=0;l<16;l++)r->L[l]=fpw(z,l);for(int l=0;l<8;l++)r->Lp[l]=X(S,l);setbk(r,S,3);
    O[nO]=*r;for(int l=0;l<16;l++)O[nO].L[l]=(l&1)?fpw(z,l-1):Z0();nO++;
    if(wbig)W[nW++]=*r;}
  for(int f=0;f<7;f++)for(int i=0;i<NS;i++){F z=pts[f][i];int chosen=(f<4&&i<2)||(f==4&&i<3);
    for(int b=0;b<2;b++){Row*r=&rows[nr++];memset(r,0,sizeof*r);
      if(f==0){F ze=z;for(int t=0;t<3;t++)ze=mul(ze,ze);svals(ze,S);
        for(int l=0;l<16;l++)r->L[l]=((l&1)==b)?fpw(z,l>>1):Z0();for(int l=0;l<8;l++)r->Lp[l]=X(S,l);setbk(r,S,3);}
      else if(f<4){svals(z,S);
        for(int l=0;l<16;l++)r->L[l]=(((l>>f)&1)==b)?mul(eqf(f,l&((1<<f)-1)),X(S,l>>(f+1))):Z0();
        for(int l=0;l<8;l++)r->Lp[l]=X(S,l<<(3-f));setbk(r,S,6-f);}
      else{int g=f-4;svals(z,S);for(int l=0;l<16;l++)r->L[l]=e0[l];
        for(int l=0;l<8;l++)r->Lp[l]=(((l>>g)&1)==b)?mul(eqp(g,l&((1<<g)-1)),X(S,l>>(g+1))):Z0();setbk(r,S,2-g);
        W[nW++]=*r;}
    }
    Row*r=&rows[nr-1];
    if(f<4){ // word slice of the point: Lp, bk of r
      if(f==3||(wbig&&!(f==2&&chosen))) W[nW++]=*r;
      if(f==2&&chosen)TG_[nT++]=*r;      // targets 0,1: the word slices of the chosen fold-2 points
    }
    if(chosen){Row*o=&O[nO];*o=*r;int L=f+1;svals(z,S);
      if(f==0){for(int l=0;l<16;l++)o->L[l]=((l>>1)&1)?mul(eps[0][l&1],fpw(z,(l>>1)-1)):Z0();}
      else if(f<3){for(int l=0;l<16;l++)o->L[l]=((l>>L)&1)?mul(eqf(L,l&((1<<L)-1)),X(S,(l>>L)-1)):Z0();}
      else if(f==3){for(int l=0;l<16;l++)o->L[l]=e0[l];for(int l=0;l<8;l++)o->Lp[l]=(l&1)?X(S,l-1):Z0();TG_[nT++]=*o;}
      else{for(int l=0;l<8;l++)o->Lp[l]=((l>>1)&1)?mul(eps[4][l&1],X(S,(l>>1)-1)):Z0();TG_[nT++]=*o;}
      nO++;}
    if(f==3&&i==NS-1){
      for(int p=0;p<2;p++){svals(pin1[p],S);Row*q=&rows[nr++];memset(q,0,sizeof*q);for(int l=0;l<16;l++)q->L[l]=e0[l];for(int l=0;l<8;l++)q->Lp[l]=X(S,l);setbk(q,S,3);W[nW++]=*q;}
      for(int p=0;p<Q0;p++){svals(fb((u64)pos0[p]),S);Row t;memset(&t,0,sizeof t);for(int l=0;l<8;l++)t.Lp[l]=X(S,l);setbk(&t,S,3);W[nW++]=t;
        for(int l0=0;l0<16;l0++){Row*q=&rows[nr++];*q=t;q->L[l0]=ONE();}}
    }
  }
  for(int k=0;k<NB;k++){Row*r=&rows[nr++];memset(r,0,sizeof*r);r->fin=1;r->k0=k;memcpy(r->L,e0,sizeof e0);memcpy(r->Lp,e1,sizeof e1);if(k<24||k>=KB)W[nW++]=*r;}
  for(int q=0;q<Q1;q++){svals(fb((u64)pos1[q]),S);Row t;memset(&t,0,sizeof t);memcpy(t.L,e0,sizeof e0);for(int k=0;k<NB;k++)t.bk[k]=X(S,k);
    for(int l0=0;l0<8;l0++){Row*r=&rows[nr++];*r=t;r->Lp[l0]=ONE();W[nW++]=*r;}}
}
static inline int ucol(int j){return j<PADS?j:PADS+(j-FIRST);}
static inline F rval(const Row*r,int k,int lp,int l){F v=mul(r->Lp[lp],r->L[l]);if(r->fin)return k==r->k0?v:Z0();return mul(v,r->bk[k]);}
static void row_U(const Row*r,F*out){for(int k=0;k<NB;k++){if(k>=24&&k<KB)continue;for(int lp=0;lp<8;lp++)for(int l=0;l<16;l++)out[ucol(128*k+16*lp+l)]=rval(r,k,lp,l);}}
static void row_word(const Row*r,F*out){int c=0;for(int k=0;k<NB;k++){if(k>=24&&k<KB)continue;for(int lp=0;lp<8;lp++)out[c++]=r->fin?(k==r->k0?r->Lp[lp]:Z0()):mul(r->Lp[lp],r->bk[k]);}}
// rank by elimination; if piv!=NULL records pivot columns; M destroyed
static int rank_el(F*M,int R,int C,int*piv){int r=0;
  for(int c=0;c<C&&r<R;c++){int p=-1;for(int i=r;i<R;i++)if(!is0(M[(size_t)i*C+c])){p=i;break;}
    if(p<0)continue;
    if(p!=r)for(int j=c;j<C;j++){F t=M[(size_t)p*C+j];M[(size_t)p*C+j]=M[(size_t)r*C+j];M[(size_t)r*C+j]=t;}
    F iv=inv(M[(size_t)r*C+c]);F*b=&M[(size_t)r*C];
    for(int i=r+1;i<R;i++){F f=M[(size_t)i*C+c];if(is0(f))continue;f=mul(f,iv);F*a=&M[(size_t)i*C];
      for(int j=c;j<C;j++)a[j]=add(a[j],mul(f,b[j]));}
    if(piv)piv[r]=c;r++;}
  return r;}
// incremental echelon basis (word level): returns 1 if v was independent
typedef struct{int C;int n;F*B;int*pc;}Ech;
static void ech_init(Ech*e,int C){e->C=C;e->n=0;e->B=malloc(sizeof(F)*(size_t)C*C);e->pc=malloc(sizeof(int)*C);}
static int ech_add(Ech*e,F*v,int commit){int C=e->C;
  for(int i=0;i<e->n;i++){F f=v[e->pc[i]];if(is0(f))continue;F*b=&e->B[(size_t)i*C];for(int j=0;j<C;j++)v[j]=add(v[j],mul(f,b[j]));}
  int p=-1;for(int j=0;j<C;j++)if(!is0(v[j])){p=j;break;}   // leading = LOWEST column; the non-pivot columns are then the degrees of the annihilator
  if(p<0)return 0; if(!commit)return 1;
  F iv=inv(v[p]);F*b=&e->B[(size_t)e->n*C];for(int j=0;j<C;j++)b[j]=mul(iv,v[j]);
  // keep reduced: eliminate column p from earlier rows
  for(int i=0;i<e->n;i++){F f=e->B[(size_t)i*C+p];if(is0(f))continue;F*a=&e->B[(size_t)i*C];for(int j=0;j<C;j++)a[j]=add(a[j],mul(f,b[j]));}
  e->pc[e->n++]=p;return 1;}

// the 14 fold-coefficient rows for q = 0 (scale-free), as functionals on U: rows 2f, 2f+1 of C (14 x NU)
static void coef_rows(F*C,const F*g0h,F gam[7][NS+1],const F*gq){
  F*w=calloc(NN,sizeof(F));F S[LOGN];
  for(int p=0;p<2;p++){F z=zh[p],ze=z;for(int i=0;i<4;i++)ze=mul(ze,ze);svals(ze,S);F zp=g0h[p];for(int l=0;l<16;l++){for(int a=0;a<NN/16;a++)w[16*a+l]=add(w[16*a+l],mul(zp,X(S,a)));zp=mul(zp,z);}}
  int len=NN;
  for(int f=0;f<7;f++){int half=len/2;
    for(int c=0;c<2;c++){F*o=&C[(size_t)(2*f+c)*NU];F eqt[64];for(int j=0;j<(1<<f);j++)eqt[j]=eqf(f,j);
      for(int J=0;J<NN;J++){if(J>=PADS&&J<FIRST)continue;int i=J>>f,j=J&((1<<f)-1);F val=c==0?((i&1)?Z0():w[i]):add(w[i],w[i^1]);o[ucol(J)]=mul(eqt[j],val);}}
    F x=xf[f];for(int i=0;i<half;i++)w[i]=add(w[2*i],mul(x,add(w[2*i],w[2*i+1])));
    for(int i=0;i<half;i++)w[i]=mul(gam[f][0],w[i]);
    for(int p=0;p<NS;p++){F z=pts[f][p];
      if(f==0){F ze=z;for(int t=0;t<3;t++)ze=mul(ze,ze);svals(ze,S);F zp=gam[f][1+p];for(int c=0;c<8;c++){for(int a=0;a<half/8;a++)w[8*a+c]=add(w[8*a+c],mul(zp,X(S,a)));zp=mul(zp,z);}}
      else{svals(z,S);for(int i=0;i<half;i++)w[i]=add(w[i],mul(gam[f][1+p],X(S,i)));}}
    if(f==3){for(int i=0;i<half;i++)w[i]=mul(gq[0],w[i]);
      for(int p=0;p<2;p++){svals(pin1[p],S);for(int i=0;i<half;i++)w[i]=add(w[i],mul(gq[1+p],X(S,i)));}
      for(int p=0;p<Q0;p++){svals(fb((u64)pos0[p]),S);for(int i=0;i<half;i++)w[i]=add(w[i],mul(gq[3+p],X(S,i)));}}
    len=half;}
  free(w);}
static const char*arg_s(int c,char**v,const char*k,const char*d){size_t L=strlen(k);for(int i=1;i<c;i++)if(!strncmp(v[i],k,L)&&v[i][L]=='=')return v[i]+L+1;return d;}
static long arg_i(int c,char**v,const char*k,long d){const char*s=arg_s(c,v,k,NULL);return s?atol(s):d;}
// position families
static void gen_pos(const char*spec,int*out,int n){
  char used[NN];memset(used,0,sizeof used);int m=0;
  // spec: comma separated items: lo:c (the c lowest), rng:a:c ([a,a+c)), mul:j:c (c multiples of 2^j from 0), top:c, sub:d:c (c random in [0,2^d)),
  // aff:d:c (c random points of a random d-dim affine subspace), list:x:y:.., rest filled uniformly at random.
  char buf[512];strncpy(buf,spec,511);buf[511]=0;
  for(char*it=strtok(buf,",");it;it=strtok(NULL,",")){
    long a=0,b=0,c=0;char nm[16];int k=sscanf(it,"%15[a-z]:%ld:%ld:%ld",nm,&a,&b,&c);(void)k;
    if(!strcmp(nm,"lo")){for(long i=0;i<a&&m<n;i++)if(!used[i]){used[i]=1;out[m++]=(int)i;}}
    else if(!strcmp(nm,"rng")){for(long i=a;i<a+b&&m<n;i++)if(i<NN&&!used[i]){used[i]=1;out[m++]=(int)i;}}
    else if(!strcmp(nm,"mul")){for(long i=0;i<b&&m<n;i++){long x=(i<<a)%NN;if(!used[x]){used[x]=1;out[m++]=(int)x;}}}
    else if(!strcmp(nm,"top")){for(long i=0;i<a&&m<n;i++){long x=NN-1-i;if(!used[x]){used[x]=1;out[m++]=(int)x;}}}
    else if(!strcmp(nm,"sub")){long cnt=0;while(cnt<b&&m<n){long x=(long)(rnd()&((1UL<<a)-1));if(!used[x]){used[x]=1;out[m++]=(int)x;cnt++;}}}
    else if(!strcmp(nm,"aff")){u64 gens[13];u64 off=rnd()%NN;for(int i=0;i<a;i++)gens[i]=rnd()%NN;long cnt=0,tries=0;
      while(cnt<b&&m<n&&tries++<100000){u64 x=off,sel=rnd();for(int i=0;i<a;i++)if((sel>>i)&1)x^=gens[i];if(!used[x]){used[x]=1;out[m++]=(int)x;cnt++;}}}
    else if(!strcmp(nm,"list")){char*p=strchr(it,':');while(p&&m<n){long x=atol(p+1);if(x>=0&&x<NN&&!used[x]){used[x]=1;out[m++]=(int)x;}p=strchr(p+1,':');}}
    else if(!strcmp(nm,"rand")){}
    else{fprintf(stderr,"bad pos item %s\n",it);exit(2);}
  }
  while(m<n){long x=(long)(rnd()%NN);if(!used[x]){used[x]=1;out[m++]=(int)x;}}
}
int main(int argc,char**argv){
  basis_init();
  {rs_=12345;for(int i=0;i<2000;i++){F a=frand(),b=frand();if(!eq(mul(a,b),mul_ref(a,b))){printf("SELFTEST FAIL\n");return 1;}}
   F a=frand_nz();if(!eq(mul(a,inv(a)),ONE())){printf("INV FAIL\n");return 1;}
   // S_b(t^b)=1, S_b vanishes on V_b
   F S[LOGN];for(int b=0;b<LOGN;b++){svals(fb(1ULL<<b),S);if(!eq(S[b],ONE())){printf("BASIS FAIL\n");return 1;}for(int c=b+1;c<LOGN;c++)if(!is0(S[c])){printf("BASIS FAIL2\n");return 1;}}}
  const char*mode=arg_s(argc,argv,"mode","word");
  long seed0=arg_i(argc,argv,"seed",1),trials=arg_i(argc,argv,"trials",1);
  const char*p0s=arg_s(argc,argv,"pos0","rand"),*p1s=arg_s(argc,argv,"pos1","rand");
  wbig=(int)arg_i(argc,argv,"wbig",0);int verbose=(int)arg_i(argc,argv,"v",0);
  int doU=(int)arg_i(argc,argv,"uexact",0),priv=(int)arg_i(argc,argv,"priv",80),doTG=(int)arg_i(argc,argv,"tg",1);
  rows=malloc(sizeof(Row)*1400);
  long nfail=0,nall=0;
  for(long seed=seed0;seed<seed0+trials;seed++){
    rs_=0xC0FFEE00ULL+(u64)seed*7919;
    gen_pos(p0s,pos0,Q0);gen_pos(p1s,pos1,Q1);
    {long cs=arg_i(argc,argv,"cseed",-1);if(cs>=0)rs_=0xABCDEF1234ULL+(u64)cs*104729;}   // cseed: fresh challenges (and mixer) for the same positions
    for(int g=0;g<7;g++)xf[g]=frand_gen();
    for(int p=0;p<2;p++){zh[p]=frand();pin1[p]=frand();}
    for(int f=0;f<7;f++)for(int i=0;i<NS;i++)pts[f][i]=frand();
    build();
    if(nr!=1330||nO!=13){printf("row count %d O %d\n",nr,nO);return 1;}
    if(!strcmp(mode,"word")){
      Ech e;ech_init(&e,NWU);F v[NWU];int dS=0;
      for(int i=0;i<nW;i++){row_word(&W[i],v);dS+=ech_add(&e,v,1);}
      int ind1[16],all=1;for(int t=0;t<nT;t++){row_word(&TG_[t],v);ind1[t]=ech_add(&e,v,0);}
      // degrees of S-perp = non-pivot columns; parity counts
      char isp[NWU];memset(isp,0,sizeof isp);for(int i=0;i<e.n;i++)isp[e.pc[i]]=1;int ne=0,no=0,nlane[8]={0};
      for(int c=0;c<NWU;c++)if(!isp[c]){if(c&1)no++;else ne++;nlane[c&7]++;}
      int tsel=(int)arg_i(argc,argv,"tsel",127);int dT=dS;int nsel=0;for(int t=0;t<nT;t++)if((tsel>>t)&1){nsel++;row_word(&TG_[t],v);dT+=ech_add(&e,v,1);}
      if(tsel!=127){printf("TSEL seed=%ld tsel=%d: %d targets add %d\n",seed,tsel,nsel,dT-dS);free(e.B);free(e.pc);continue;}
      if(arg_i(argc,argv,"all56",0)){F S[LOGN];int a5=0,a6=0;for(int s=0;s<NS;s++){svals(pts[4][s],S);Row o;memset(&o,0,sizeof o);
          for(int l=0;l<8;l++)o.Lp[l]=((l>>1)&1)?mul(eps[4][l&1],X(S,(l>>1)-1)):Z0();for(int k=0;k<NB;k++)o.bk[k]=X(S,4*k);row_word(&o,v);a5+=ech_add(&e,v,1);}
        for(int s=0;s<NS;s++){svals(pts[5][s],S);Row o;memset(&o,0,sizeof o);
          for(int l=0;l<8;l++)o.Lp[l]=((l>>2)&1)?mul(eps[4][l&1],eps[5][(l>>1)&1]):Z0();for(int k=0;k<NB;k++)o.bk[k]=X(S,2*k);row_word(&o,v);a6+=ech_add(&e,v,1);}
        printf("ALL56 seed=%ld: beyond S_w + 7 targets (which added %d): the 5 level-5 O's add %d more, then the 5 level-6 O's add %d\n",seed,dT-dS,a5,a6);}
      int extra4=0;if(arg_i(argc,argv,"all4",0)){F S[LOGN];for(int s=0;s<NS+2+Q0;s++){F zt=s<NS?pts[3][s]:s<NS+2?pin1[s-NS]:fb((u64)pos0[s-NS-2]);svals(zt,S);Row o;memset(&o,0,sizeof o);
        for(int l=0;l<8;l++)o.Lp[l]=(l&1)?X(S,l-1):Z0();for(int k=0;k<NB;k++)o.bk[k]=X(S,8*k);row_word(&o,v);extra4+=ech_add(&e,v,1);}
        printf("ALL4 seed=%ld: the 65 level-4 O's add %d dimensions beyond S_w + 7 targets (final codim %d)\n",seed,extra4,NWU-dT-extra4);}
      all=(dT==dS+nT);nall++;if(!all)nfail++;
      printf("WORD seed=%ld pos0=%s pos1=%s wbig=%d | gens=%d dimS=%d codim=%d free(even,odd)=(%d,%d) lanes=%d/%d/%d/%d/%d/%d/%d/%d | targets=%d rank+=%d single=",seed,p0s,p1s,wbig,nW,dS,NWU-dS,ne,no,nlane[0],nlane[1],nlane[2],nlane[3],nlane[4],nlane[5],nlane[6],nlane[7],nT,dT-dS);
      for(int t=0;t<nT;t++)printf("%d",ind1[t]);printf(" => %s\n",all?"W51 certified":"W51 FAILS at this point");
      if(verbose){printf("  pos0:");for(int i=0;i<Q0;i++)printf(" %d",pos0[i]);printf("\n  pos1:");for(int i=0;i<Q1;i++)printf(" %d",pos1[i]);printf("\n");}
      free(e.B);free(e.pc);
    }else if(!strcmp(mode,"dump")){ // one HNKX4 dump of the executing prover (rule P build of the replay harness)
      const char*fn=arg_s(argc,argv,"file",NULL);FILE*fp=fopen(fn,"rb");if(!fp){printf("open\n");return 1;}char magic[8];if(fread(magic,8,1,fp)!=1||memcmp(magic,"HNKX4",5)){printf("magic\n");return 1;}
      #define RDU() ({u64 x_;if(fread(&x_,8,1,fp)!=1){printf("eof\n");return 1;}x_;})
      #define RDF() ({F x_;if(fread(&x_,16,1,fp)!=1){printf("eof\n");return 1;}x_;})
      u64 hd[13];for(int i=0;i<13;i++)hd[i]=RDU();
      if(hd[0]!=13||hd[1]!=4||hd[2]!=3||hd[3]!=3692||hd[4]!=PADS||hd[5]!=4500||hd[6]!=FIRST||hd[7]!=128||hd[12]!=7){printf("geometry mismatch\n");return 1;}
      for(int i=0;i<7;i++)if(RDU()!=NS){printf("sample counts\n");return 1;}
      static int pi_[NN];static F sc[NN];int nmix=(int)RDU();if(nmix!=NN-FIRST){printf("nmix\n");return 1;}
      for(int j=0;j<NN;j++)pi_[j]=-1;for(int i=0;i<nmix;i++){int pos=(int)RDU(),pad=(int)RDU();F sv=RDF();pi_[pos]=pad;sc[pos]=sv;}
      int qzero=1;for(int i=0;i<3692;i++){F t=RDF();if(!is0(t))qzero=0;}
      int nch=(int)RDU();F*ch=malloc(sizeof(F)*nch);for(int i=0;i<nch;i++)ch[i]=RDF();
      if((int)RDU()!=Q0){printf("q0\n");return 1;}for(int i=0;i<Q0;i++)pos0[i]=(int)RDU();if((int)RDU()!=Q1){printf("q1\n");return 1;}for(int i=0;i<Q1;i++)pos1[i]=(int)RDU();
      int nrh=(int)RDU(),hrank=(int)RDU();F*MH=malloc(sizeof(F)*(size_t)nrh*PADS);if(fread(MH,16,(size_t)nrh*PADS,fp)!=(size_t)nrh*PADS){printf("eof matrix\n");return 1;}fclose(fp);
      F g0h[2],gam[7][NS+1],gq[3+Q0];int c=0;zh[0]=ch[c++];zh[1]=ch[c++];c++;g0h[0]=ch[c++];g0h[1]=ch[c++];
      for(int f=0;f<4;f++){for(int i=0;i<NS;i++)pts[f][i]=ch[c++];xf[f]=ch[c++];for(int i=0;i<=NS;i++)gam[f][i]=ch[c++];}
      pin1[0]=ch[c++];pin1[1]=ch[c++];for(int i=0;i<3+Q0;i++)gq[i]=ch[c++];
      for(int f=4;f<7;f++){for(int i=0;i<NS;i++)pts[f][i]=ch[c++];xf[f]=ch[c++];for(int i=0;i<=NS;i++)gam[f][i]=ch[c++];}
      if(c!=nch||nrh!=1344){printf("challenge count %d vs %d rows %d\n",c,nch,nrh);return 1;}
      // mixer facts
      int minpad=PADS,lane_ok=1;for(int lam=0;lam<128;lam++){char used[PADS];memset(used,0,sizeof used);for(int i=0;i<NB-KB;i++){int p=pi_[FIRST+lam+128*i];if(p<0||p%128==lam||used[p])lane_ok=0;else used[p]=1;if(p<minpad)minpad=p;}}
      build();
      // harness row order: header 2; folds 0..3: 10 DEEP rows + 2 coefficient rows; pins 2; level-0 928; folds 4..6: 10 + 2; final 64; level-1 264
      int hidx[1330],cidx[14],n=0,r=0;for(int i=0;i<2;i++)hidx[n++]=r++;for(int f=0;f<4;f++){for(int i=0;i<10;i++)hidx[n++]=r++;cidx[2*f]=r++;cidx[2*f+1]=r++;}
      for(int i=0;i<2+928;i++)hidx[n++]=r++;for(int f=4;f<7;f++){for(int i=0;i<10;i++)hidx[n++]=r++;cidx[2*f]=r++;cidx[2*f+1]=r++;}for(int i=0;i<64+264;i++)hidx[n++]=r++;
      F*tmp=malloc(sizeof(F)*NU),*o=malloc(sizeof(F)*PADS);long bad=0,badc=0;
      F*TGm=malloc(sizeof(F)*(size_t)(nr+13)*PADS);
      for(int i=0;i<nr+13;i++){const Row*rw=i<nr?&rows[i]:&O[i-nr];row_U(rw,tmp);memcpy(o,tmp,sizeof(F)*PADS);for(int j=FIRST;j<NN;j++){F t=tmp[ucol(j)];if(!is0(t))o[pi_[j]]=add(o[pi_[j]],mul(sc[j],t));}
        memcpy(&TGm[(size_t)i*PADS],o,sizeof(F)*PADS);if(i<nr)for(int j=0;j<PADS;j++)if(!eq(o[j],MH[(size_t)hidx[i]*PADS+j]))bad++;}
      if(qzero){F*C=malloc(sizeof(F)*(size_t)14*NU);coef_rows(C,g0h,gam,gq);for(int i=0;i<14;i++){F*cr=&C[(size_t)i*NU];memcpy(o,cr,sizeof(F)*PADS);for(int j=FIRST;j<NN;j++){F t=cr[ucol(j)];if(!is0(t))o[pi_[j]]=add(o[pi_[j]],mul(sc[j],t));}
          for(int j=0;j<PADS;j++)if(!eq(o[j],MH[(size_t)cidx[i]*PADS+j]))badc++;}free(C);}
      int rH=rank_el(MH,1344,PADS,NULL);int rT=rank_el(TGm,nr+13,PADS,NULL);
      Ech e;ech_init(&e,NWU);F v[NWU];int dS=0;for(int i=0;i<nW;i++){row_word(&W[i],v);dS+=ech_add(&e,v,1);}int dT=dS;for(int t=0;t<nT;t++){row_word(&TG_[t],v);dT+=ech_add(&e,v,1);}
      printf("DUMP %s: q=%s harness rank %d | mixer: per-lane injective and off-residue=%d, least selected pad=%d | own nc rows o G vs prover (1330 x 3072 entries): %ld mismatches | own coefficient rows o G vs prover (14 x 3072): %s%ld mismatches | own rank of the prover matrix=%d | rank(T G) with the prover's mixer and challenges=%d | word level: dim S_w=%d, 7 targets add %d\n",
        fn,qzero?"zero":"nonzero",hrank,lane_ok,minpad,bad,qzero?"":"(q nonzero: not compared) ",badc,rH,rT,dS,dT-dS);
      nall++;if(bad||badc||rH!=1294||rT!=1294||dT-dS!=7)nfail++;
    }else if(!strcmp(mode,"vfull")){ // rank on U of nc and of V_0 = nc + 14 coefficient rows (q = 0; scale-free)
      int R=nr+14;F*M=malloc(sizeof(F)*(size_t)R*NU);
      F g0[2],gam[7][NS+1],gq[3+Q0];for(int i=0;i<2;i++)g0[i]=frand();for(int f=0;f<7;f++)for(int i=0;i<=NS;i++)gam[f][i]=frand();for(int i=0;i<3+Q0;i++)gq[i]=frand();
      coef_rows(&M[(size_t)nr*NU],g0,gam,gq);
      for(int i=0;i<nr;i++)row_U(&rows[i],&M[(size_t)i*NU]);
      // rank of nc, then of nc + 14 coefficient rows, by one elimination with the nc rows first (row pivoting keeps order irrelevant for the rank)
      F*M1=malloc(sizeof(F)*(size_t)nr*NU);memcpy(M1,M,sizeof(F)*(size_t)nr*NU);int rnc=rank_el(M1,nr,NU,NULL);free(M1);
      int rv=rank_el(M,R,NU,NULL);free(M);
      nall++;if(rv!=rnc+13)nfail++;
      printf("VFULL seed=%ld pos0=%s pos1=%s | rank_U(nc)=%d rank_U(V_0)=%d (difference %d) => %s\n",seed,p0s,p1s,rnc,rv,rv-rnc,rv==rnc+13?"rank_U(V_0)=rank_U(nc)+13":"rank_U(V_0) < rank_U(nc)+13 AT THIS POINT");
    }else{ // full
      int R=nr+13;int rUnc=-1,rUT=-1,rTG=-1,rNG=-1;
      if(doU){F*M=malloc(sizeof(F)*(size_t)R*NU);for(int i=0;i<nr;i++)row_U(&rows[i],&M[(size_t)i*NU]);
        rUnc=rank_el(M,nr,NU,NULL);
        for(int i=0;i<nr;i++)row_U(&rows[i],&M[(size_t)i*NU]);for(int i=0;i<13;i++)row_U(&O[i],&M[(size_t)(nr+i)*NU]);
        rUT=rank_el(M,R,NU,NULL);free(M);}
      if(doTG){ // rule P_priv, ideal law: per final lane a uniform injection of the 29 positions into {pad in [16 priv,3072): pad mod 128 != lane}
        static int pi_[NN-FIRST];static F sc[NN-FIRST];int cand[PADS];
        for(int lam=0;lam<128;lam++){int nc_=0;for(int pd=16*priv;pd<PADS;pd++)if(pd%128!=lam)cand[nc_++]=pd;
          for(int i=0;i<NB-KB;i++){int j=i+(int)(rnd()%(u64)(nc_-i));int t=cand[i];cand[i]=cand[j];cand[j]=t;pi_[128*i+lam]=cand[i];}}
        for(int u=0;u<NN-FIRST;u++)sc[u]=frand_nz();
        F*M=malloc(sizeof(F)*(size_t)R*PADS);F*tmp=malloc(sizeof(F)*NU);
        for(int i=0;i<R;i++){const Row*r=i<nr?&rows[i]:&O[i-nr];row_U(r,tmp);F*o=&M[(size_t)i*PADS];memcpy(o,tmp,sizeof(F)*PADS);
          for(int u=0;u<NN-FIRST;u++){F t=tmp[PADS+u];if(!is0(t))o[pi_[u]]=add(o[pi_[u]],mul(sc[u],t));}}
        F*M2=NULL;if(arg_i(argc,argv,"ncg",0)){M2=malloc(sizeof(F)*(size_t)nr*PADS);memcpy(M2,M,sizeof(F)*(size_t)nr*PADS);rNG=rank_el(M2,nr,PADS,NULL);free(M2);}
        rTG=rank_el(M,R,PADS,NULL);free(M);free(tmp);
        int minpad=PADS;for(int u=0;u<NN-FIRST;u++)if(pi_[u]<minpad)minpad=pi_[u];
        printf("FULL seed=%ld pos0=%s pos1=%s priv=%d (least selected pad %d) | rank_U(nc)=%d rank_U(T)=%d rank(ncG)=%d rank(TG)=%d",seed,p0s,p1s,priv,minpad,rUnc,rUT,rNG,rTG);
      }else printf("FULL seed=%ld pos0=%s pos1=%s | rank_U(nc)=%d rank_U(T)=%d",seed,p0s,p1s,rUnc,rUT);
      int ok=0;const char*why="";
      if(rTG==1294){ok=1;why="rank(TG)=1294=1281+13: H51 certified, no mixer loss";}
      else if(doU&&rUT==rUnc+13&&(!doTG||rTG==rUT)){ok=1;why="rank_U(T)=rank_U(nc)+13 at this point (non-general set)";}
      nall++;if(!ok)nfail++;printf(" => %s\n",ok?why:"NOT CERTIFIED");
    }
    fflush(stdout);
  }
  printf("SUMMARY mode=%s instances=%ld not-certified=%ld\n",mode,nall,nfail);
  return 0;
}
