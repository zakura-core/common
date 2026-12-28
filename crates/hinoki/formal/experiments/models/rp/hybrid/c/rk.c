// rp-hybrid: own exact rank checker for harness dumps (format HNKX4, written by mode=x5-run).
// Own GF(2^128) arithmetic (X^128+X^7+X^2+X+1, bit i = coeff of X^i; PCLMUL with a bit-serial self test).
// Checks, per dump:
//  M  the mixer list against the selection rule: positions = [first_block, words) once each, pad in [reserve, pads),
//     pad mod final_lanes != pos mod final_lanes, injective per final lane, nonzero scales; cluster statistics
//  G  matching deficiency of the proof's graphs (pi only): (KS) all mixed words + selectable pad words; (G) K_mix =
//     first / last kappa mixed blocks as words, other blocks as block vertices; right side = pads [reserve', pads)
//  R  a = rank(V G) by exact elimination, against the harness value
//  P  for every probe row of level 0 / 1: d_x = rank[V G; R_x G] - rank(V G), against the harness value;
//     level 0: the private columns of R_x G (pads < reserve): entry (lane l', pad 16a+l) = [l = l'] c_a, c_0 = 1, c_1 = from_bits(x)
// usage: rk dump.bin reserve [kappa]
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <wmmintrin.h>
#include <emmintrin.h>
#include <smmintrin.h>
typedef __m128i gf;
static inline gf gadd(gf a, gf b){ return _mm_xor_si128(a,b); }
static inline int gz(gf a){ return _mm_testz_si128(a,a); }
static inline gf gmul(gf a, gf b){
  __m128i t0=_mm_clmulepi64_si128(a,b,0x00), t3=_mm_clmulepi64_si128(a,b,0x11);
  __m128i t1=_mm_xor_si128(_mm_clmulepi64_si128(a,b,0x10),_mm_clmulepi64_si128(a,b,0x01));
  __m128i lo=_mm_xor_si128(t0,_mm_slli_si128(t1,8)), hi=_mm_xor_si128(t3,_mm_srli_si128(t1,8));
  const __m128i P=_mm_set_epi64x(0,0x87);
  // fold hi: hi = h1*X^64 + h0 ; hi*X^128 = hi*0x87
  __m128i u=_mm_clmulepi64_si128(hi,P,0x01);           // h1*0x87 : 72 bits, at X^64
  __m128i v=_mm_clmulepi64_si128(hi,P,0x00);           // h0*0x87 : at X^0
  lo=_mm_xor_si128(lo,v); lo=_mm_xor_si128(lo,_mm_slli_si128(u,8));
  __m128i w=_mm_srli_si128(u,8);                        // overflow of h1*0x87 above X^128 (8 bits)
  lo=_mm_xor_si128(lo,_mm_clmulepi64_si128(w,P,0x00));
  return lo;
}
typedef unsigned __int128 u128;
static u128 slowmul(u128 a,u128 b){ u128 r=0; for(int i=0;i<128;i++){ if(b&1) r^=a; b>>=1; int c=(int)(a>>127); a<<=1; if(c) a^=0x87; } return r; }
static inline gf from128(u128 x){ return _mm_set_epi64x((uint64_t)(x>>64),(uint64_t)x); }
static inline u128 to128(gf a){ return ((u128)(uint64_t)_mm_extract_epi64(a,1)<<64)|(uint64_t)_mm_extract_epi64(a,0); }
static gf ginv(gf a){ gf r=from128(1), b=a; // a^(2^128-2)
  for(int i=1;i<128;i++){ b=gmul(b,b); r=gmul(r,b);} return r; }
static uint64_t rs=88172645463325252ULL; static uint64_t xr(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static FILE*f; static uint64_t ru(void){ uint64_t x; if(fread(&x,8,1,f)!=1){fprintf(stderr,"short read\n");exit(2);} return x; }
static int C; // columns
typedef struct { gf*row; int col; } piv;
static piv*B; static int nb;
// reduce r against the basis in insertion order; returns first nonzero column or -1
static int reduce_row(gf*r){
  for(int p=0;p<nb;p++){ gf c=r[B[p].col]; if(gz(c)) continue; gf*b=B[p].row; for(int j=0;j<C;j++) r[j]=gadd(r[j],gmul(c,b[j])); }
  for(int j=0;j<C;j++) if(!gz(r[j])) return j; return -1; }
static int add_row(gf*r){ int c=reduce_row(r); if(c<0) return 0; gf iv=ginv(r[c]); gf*n=aligned_alloc(16,sizeof(gf)*C);
  for(int j=0;j<C;j++) n[j]=gmul(iv,r[j]); B[nb].row=n; B[nb].col=c; nb++; return 1; }
// bipartite matching (Kuhn)
static int nL,nR,*adjs,*adjo,*mr,*seen,stamp;
static int tryk(int u){ for(int e=adjo[u];e<adjo[u+1];e++){ int v=adjs[e]; if(seen[v]==stamp) continue; seen[v]=stamp; if(mr[v]<0||tryk(mr[v])){ mr[v]=u; return 1; } } return 0; }
static int matching(void){ for(int v=0;v<nR;v++){mr[v]=-1;seen[v]=0;} stamp=0; int m=0; for(int u=0;u<nL;u++){ stamp++; m+=tryk(u);} return m; }
int main(int argc,char**argv){
  // self test of the arithmetic
  for(int i=0;i<20000;i++){ u128 a=((u128)xr()<<64)|xr(), b=((u128)xr()<<64)|xr(); if(i<4){ a=~(u128)0; if(i&1) b=~(u128)0; if(i&2) b=(u128)1<<127; }
    if(to128(gmul(from128(a),from128(b)))!=slowmul(a,b)){ printf("SELFTEST FAIL\n"); return 3; } }
  { gf a=from128(((u128)xr()<<64)|xr()); if(to128(gmul(a,ginv(a)))!=1){ printf("INV FAIL\n"); return 3; } }
  f=fopen(argv[1],"rb"); if(!f){perror("open");return 2;} int reserve=atoi(argv[2]); int kappa=argc>3?atoi(argv[3]):0;
  char magic[8]; if(fread(magic,8,1,f)!=1||memcmp(magic,"HNKX4",5)){ printf("bad magic\n"); return 2; }
  uint64_t packed_log=ru(),l0log=ru(),l1log=ru(),data=ru(),pads=ru(),start=ru(),fb=ru(),fl=ru(),n0=ru(),n1=ru(),bs=ru(),lp=ru(),nf=ru();
  uint64_t fs[16]; for(uint64_t i=0;i<nf;i++) fs[i]=ru();
  uint64_t words=1ULL<<packed_log; C=pads;
  printf("dump %s\n  N=2^%lu data=%lu pads=%lu start=%lu first_block=%lu final_lanes=%lu rows0=%lu rows1=%lu lanes=%d/%d header_pins=%lu l1_pins=%lu folds=",argv[1],packed_log,data,pads,start,fb,fl,n0,n1,1<<l0log,1<<l1log,bs,lp);
  for(uint64_t i=0;i<nf;i++) printf("%lu ",fs[i]); printf("\n");
  uint64_t nm=ru(); int*pi=malloc(sizeof(int)*words); for(uint64_t i=0;i<words;i++) pi[i]=-1;
  int bad_range=0,bad_res=0,bad_lane=0,bad_dup=0,bad_scale=0,bad_inj=0; int*cl=calloc(pads,sizeof(int));
  unsigned char*used=calloc((size_t)fl*pads,1); int minpad=1<<30;
  for(uint64_t i=0;i<nm;i++){ uint64_t pos=ru(),pad=ru(); uint64_t s[2]; if(fread(s,16,1,f)!=1) return 2;
    if(pos<fb||pos>=words){bad_range++;continue;} if(pi[pos]>=0) bad_dup++; pi[pos]=pad;
    if(pad>=pads||(int)pad<reserve) bad_res++; if(pad%fl==pos%fl) bad_lane++; if(!(s[0]|s[1])) bad_scale++;
    if(pad<pads){ if(used[(pos%fl)*pads+pad]) bad_inj++; used[(pos%fl)*pads+pad]=1; cl[pad]++; if((int)pad<minpad) minpad=pad; } }
  int unmixed=0; for(uint64_t p=fb;p<words;p++) if(pi[p]<0) unmixed++;
  int maxc=0,unusedsel=0,selbelow=0; for(uint64_t p=0;p<pads;p++){ if(cl[p]>maxc) maxc=cl[p]; if((int)p>=reserve&&cl[p]==0) unusedsel++; if((int)p<reserve&&cl[p]) selbelow++; }
  int nmb=(words-fb)/fl;
  printf("  M mixer: triples=%lu (=%lu*%d) out_of_range=%d dup=%d unmixed=%d pad<reserve(%d) or >=pads=%d same_lane=%d not_injective_in_lane=%d zero_scale=%d | min pad=%d, private pads selected=%d, max cluster=%d, selectable pads never selected=%d  => %s\n",
    nm,fl,nmb,bad_range,bad_dup,unmixed,reserve,bad_res,bad_lane,bad_inj,bad_scale,minpad,selbelow,maxc,unusedsel,
    (nm==fl*(uint64_t)nmb&&!bad_range&&!bad_dup&&!unmixed&&!bad_res&&!bad_lane&&!bad_inj&&!bad_scale)?"RULE OK":"RULE VIOLATED");
  // matching graphs. right side: pads [R0, pads) with R0 = reserve if reserve>0 else argv-dependent (stock: reserve of the proof)
  { int R0=reserve; nR=pads-R0; int npw=(pads-R0)/16; int mw=(words-fb)/16; int nblk=nmb;
    for(int variant=0;variant<3;variant++){
      // variant 0: all mixed words (KS graph, only if small); 1: first kappa blocks as words; 2: last kappa blocks as words
      if(variant==0&&mw>2000) continue; if(variant>0&&(kappa<=0||kappa>nblk)) continue;
      int maxL=npw+mw+nblk; adjo=malloc(sizeof(int)*(maxL+1)); adjs=malloc(sizeof(int)*(npw*16+(words-fb))); mr=malloc(sizeof(int)*nR); seen=malloc(sizeof(int)*nR);
      nL=0; int ne=0; int dead=0;
      for(int w=0;w<npw;w++){ adjo[nL++]=ne; for(int l=0;l<16;l++) adjs[ne++]=w*16+l; }
      for(int b=0;b<nblk;b++){ int asw = variant==0 || (variant==1&&b<kappa) || (variant==2&&b>=nblk-kappa);
        if(asw){ for(int w=0;w<8;w++){ adjo[nL++]=ne; int e0=ne; for(int l=0;l<16;l++){ int p=pi[fb+b*128+w*16+l]; if(p>=R0) adjs[ne++]=p-R0; } if(ne==e0) dead++; } }
        else { adjo[nL++]=ne; for(int c=0;c<128;c++){ int p=pi[fb+b*128+c]; if(p>=R0) adjs[ne++]=p-R0; } } }
      adjo[nL]=ne; int m=matching();
      printf("  G matching (%s, right = pads [%d,%lu) = %d): left=%d (pad words %d) edges=%d dead words=%d matching=%d deficiency=%d\n",
        variant==0?"KS graph: all mixed words":variant==1?"K_mix = first kappa blocks":"K_mix = last kappa blocks",R0,pads,nR,nL,npw,ne,dead,m,nL-m);
      free(adjo);free(adjs);free(mr);free(seen); } }
  // q, challenges, positions
  fseek(f,(long)data*16,SEEK_CUR); uint64_t nc=ru(); fseek(f,(long)nc*16,SEEK_CUR);
  uint64_t nq[2]; uint64_t*pos[2]; for(int l=0;l<2;l++){ nq[l]=ru(); pos[l]=malloc(8*nq[l]); for(uint64_t i=0;i<nq[l];i++) pos[l][i]=ru(); }
  printf("  challenges=%lu positions L0=%lu L1=%lu ; L0 first: ",nc,nq[0],nq[1]); for(uint64_t i=0;i<nq[0]&&i<8;i++) printf("%lu ",pos[0][i]); printf("\n");
  uint64_t nrows; if(fread(&nrows,8,1,f)!=1){ printf("  header-only dump\n"); return 0; } uint64_t hrank=ru();
  B=malloc(sizeof(piv)*(nrows+64)); nb=0; gf*r=aligned_alloc(16,sizeof(gf)*C);
  int privrank_cols=0;
  for(uint64_t i=0;i<nrows;i++){ if(fread(r,16,C,f)!=(size_t)C) return 2; add_row(r); }
  int a=nb; for(int p=0;p<nb;p++) if(B[p].col<reserve) privrank_cols++;
  printf("  R rank(V G) = %d (rows %lu, cols %d); harness pad-rank %lu : %s ; pivots in private columns: %d\n",a,nrows,C,hrank,a==(int)hrank?"EQUAL":"DIFFERENT",privrank_cols);
  int lanes[2]={1<<l0log,1<<l1log};
  int maxp = strstr(argv[1],"honest") ? 24 : 1<<30;  // honest dumps: the first 24 probes of each level (all rows are generic there by the harness scan)
  for(int lev=0;lev<2;lev++){ uint64_t np=ru(); int hist[17]={0}; int mism=0,minD=99,privbad=0; int low=0; uint64_t done=0;
    for(uint64_t k=0;k<np;k++){ uint64_t x=ru(),hr=ru(),cls=ru(); (void)cls; int d=0;
      if((int)k>=maxp){ fseek(f,(long)lanes[lev]*C*16,SEEK_CUR); continue; } done++;
      for(int l=0;l<lanes[lev];l++){ if(fread(r,16,C,f)!=(size_t)C) return 2;
        if(lev==0&&reserve>0){ for(int j=0;j<reserve;j++){ if((j&15)!=l){ if(!gz(r[j])) privbad++; } }
          if(to128(r[l])!=1) privbad++; if(to128(r[16+l])!=(u128)x) privbad++; }
        d+=add_row(r); }
      // remove the probe rows from the basis again
      while(nb>a){ nb--; free(B[nb].row); }
      hist[d]++; if(d<minD) minD=d; if(d!=(int)hr) mism++; if(d<=2) low++;
      if(d!=(int)hr||d<lanes[lev]-lev) printf("     L%d probe row %lu: d=%d harness=%lu class=%lu\n",lev,x,d,hr,cls); }
    printf("  P level %d: probes checked=%lu of %lu min d=%d hist",lev,done,np,minD); for(int d=0;d<=16;d++) if(hist[d]) printf(" %d:%d",d,hist[d]);
    printf(" | d<=2: %d | differs from harness: %d",low,mism); if(lev==0&&reserve>0) printf(" | private-column structure violations: %d",privbad); printf("\n"); }
  printf("  DONE\n"); return 0; }
