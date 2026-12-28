// REVIEW: independent kernel computation for (CV) on a dumped view matrix.
// Own code: GF(2^128) (x^128+x^7+x^2+x+1), dense elimination of [B | I], data parts, span test.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <wmmintrin.h>
#include <emmintrin.h>
typedef __m128i fe;
static inline fe fmul(fe a, fe b){
  __m128i lo=_mm_clmulepi64_si128(a,b,0x00), hi=_mm_clmulepi64_si128(a,b,0x11);
  __m128i m1=_mm_clmulepi64_si128(a,b,0x10), m2=_mm_clmulepi64_si128(a,b,0x01);
  __m128i mid=_mm_xor_si128(m1,m2);
  lo=_mm_xor_si128(lo,_mm_slli_si128(mid,8)); hi=_mm_xor_si128(hi,_mm_srli_si128(mid,8));
  // reduce hi*x^128 = hi*0x87
  const __m128i p=_mm_set_epi64x(0,0x87);
  __m128i t1=_mm_clmulepi64_si128(hi,p,0x01); // hi.high * 0x87 -> up to 72 bits, at x^64
  __m128i t0=_mm_clmulepi64_si128(hi,p,0x00); // hi.low * 0x87
  lo=_mm_xor_si128(lo,t0);
  lo=_mm_xor_si128(lo,_mm_slli_si128(t1,8));
  __m128i sp=_mm_srli_si128(t1,8); // spill above x^128
  lo=_mm_xor_si128(lo,_mm_clmulepi64_si128(sp,p,0x00));
  return lo;
}
// bit-serial reference
static void smul(const uint64_t a[2], const uint64_t b[2], uint64_t r[2]){
  uint64_t z0=0,z1=0,v0=a[0],v1=a[1];
  for(int i=0;i<128;i++){ if((b[i>>6]>>(i&63))&1){z0^=v0;z1^=v1;}
    uint64_t c=v1>>63; v1=(v1<<1)|(v0>>63); v0=(v0<<1)^(c?0x87:0); }
  r[0]=z0;r[1]=z1;
}
static inline int fzero(fe a){ return _mm_movemask_epi8(_mm_cmpeq_epi8(a,_mm_setzero_si128()))==0xFFFF; }
static inline int feq(fe a, fe b){ return fzero(_mm_xor_si128(a,b)); }
static fe fone(void){ return _mm_set_epi64x(0,1); }
static fe finv(fe a){ // a^(2^128-2)
  fe r=fone(), s=a; // exponent bits 1..127 set
  s=fmul(s,s);
  for(int i=1;i<128;i++){ r=fmul(r,s); s=fmul(s,s);} return r; }
static uint64_t rs=88172645463325252ULL;
static uint64_t rnd(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static void rd(void*p,size_t s,FILE*f){ if(fread(p,1,s,f)!=s){fprintf(stderr,"short read\n");exit(2);} }
// eliminate rows (each of width w); returns rank. piv[] gets pivot cols. rows modified in place. limit: pivots only in cols < lim
static size_t echelon(fe**rows,size_t n,size_t w,size_t lim,int*isdep){
  size_t rank=0; size_t*pc=malloc(n*sizeof*pc); size_t*pr=malloc(n*sizeof*pr);
  for(size_t i=0;i<n;i++){
    fe*r=rows[i];
    for(size_t k=0;k<rank;k++){ fe c=r[pc[k]]; if(!fzero(c)){ fe*p=rows[pr[k]]; for(size_t j=pc[k];j<w;j++) r[j]=_mm_xor_si128(r[j],fmul(c,p[j])); } }
    size_t j=0; while(j<lim && fzero(r[j])) j++;
    if(j==lim){ isdep[i]=1; continue; }
    isdep[i]=0; fe iv=finv(r[j]); for(size_t t=j;t<w;t++) r[t]=fmul(r[t],iv);
    pc[rank]=j; pr[rank]=i; rank++;
  }
  free(pc);free(pr); return rank;
}
int main(int argc,char**argv){
  // self-test
  for(int t=0;t<2000;t++){ uint64_t a[2]={rnd(),rnd()},b[2]={rnd(),rnd()},r[2],q[2]; smul(a,b,r);
    fe x=fmul(_mm_loadu_si128((void*)a),_mm_loadu_si128((void*)b)); _mm_storeu_si128((void*)q,x);
    if(q[0]!=r[0]||q[1]!=r[1]){fprintf(stderr,"mul selftest fail\n");return 3;}
    if(t<20){ fe ai=finv(_mm_loadu_si128((void*)a)); if(!feq(fmul(ai,_mm_loadu_si128((void*)a)),fone())){fprintf(stderr,"inv fail\n");return 3;} } }
  FILE*f=fopen(argv[1],"rb"); if(!f){perror("open");return 2;}
  uint64_t h[14]; rd(h,sizeof h,f);
  size_t n=h[0],N=h[1],P=h[2],A=h[3],start=h[4],fb=h[5],L=h[6],ml=h[7];
  int e_acc=h[8]; size_t e_rank=h[9],e_ker=h[10],e_leak=h[11],e_zero=h[12],e_bad=h[13];
  if(start+A!=N){fprintf(stderr,"layout?\n");return 2;}
  size_t*mpos=malloc(ml*sizeof*mpos),*mpad=malloc(ml*sizeof*mpad); fe*msc=_mm_malloc(ml*16,16);
  for(size_t i=0;i<ml;i++){ uint64_t a,b; rd(&a,8,f); rd(&b,8,f); rd(&msc[i],16,f); mpos[i]=a; mpad[i]=b;
    if(b>=P||a<fb||a>=N||fzero(msc[i])){fprintf(stderr,"bad mixer entry\n");return 2;} if(a%L==b%L){fprintf(stderr,"mixer lane rule violated\n");} }
  fe*q=_mm_malloc(A*16,16); rd(q,A*16,f);
  // optional message file
  fe*msg=NULL,*vals=NULL; size_t nv=0;
  if(argc>2){ FILE*g=fopen(argv[2],"rb"); if(g){ uint64_t a,b; rd(&a,8,g); rd(&b,8,g); if(a!=N){fprintf(stderr,"msg len\n");return 2;} nv=b; msg=_mm_malloc(N*16,16); vals=_mm_malloc(nv*16,16); rd(msg,N*16,g); rd(vals,nv*16,g); fclose(g);} }
  size_t W=P+n; // [B | I]
  fe**rows=malloc(n*sizeof*rows); fe**dm=malloc(n*sizeof*dm); fe*w=_mm_malloc(N*16,16);
  size_t viewbad=0, zero_cols_nonzero=0;
  for(size_t r=0;r<n;r++){
    rd(w,N*16,f);
    rows[r]=_mm_malloc(W*16,16); memset(rows[r],0,W*16);
    memcpy(rows[r],w,P*16);
    for(size_t i=0;i<ml;i++) if(!fzero(w[mpos[i]])) rows[r][mpad[i]]=_mm_xor_si128(rows[r][mpad[i]],fmul(msc[i],w[mpos[i]]));
    rows[r][P+r]=fone();
    dm[r]=_mm_malloc(A*16,16); memcpy(dm[r],w+start,A*16);
    if(msg && nv==n){ fe s=_mm_setzero_si128(); for(size_t j=0;j<N;j++) if(!fzero(w[j])&&!fzero(msg[j])) s=_mm_xor_si128(s,fmul(w[j],msg[j])); if(!feq(s,vals[r])) viewbad++; }
  }
  fclose(f);
  // message consistency: msg = G r + iota d ?
  size_t msgbad=0;
  if(msg){ for(size_t j=P;j<fb;j++) if(!fzero(msg[j])) msgbad++; }
  int*dep=malloc(n*sizeof*dep);
  size_t rank=echelon(rows,n,W,P,dep);
  size_t ker=n-rank;
  // kernel vectors: rows[i]+P.. for dep rows; data parts
  fe**dp=malloc((ker+1)*sizeof*dp); size_t kk=0, datafree=0, bad=0;
  int qnz=-1; for(size_t i=0;i<A;i++) if(!fzero(q[i])){qnz=i;break;}
  fe qinv=_mm_setzero_si128(); if(qnz>=0) qinv=finv(q[qnz]);
  for(size_t i=0;i<n;i++) if(dep[i]){
    fe*c=rows[i]+P; fe*d=_mm_malloc(A*16,16); memset(d,0,A*16);
    for(size_t r=0;r<n;r++) if(!fzero(c[r])){ fe cr=c[r]; fe*x=dm[r]; for(size_t j=0;j<A;j++) d[j]=_mm_xor_si128(d[j],fmul(cr,x[j])); }
    int z=1; for(size_t j=0;j<A;j++) if(!fzero(d[j])){z=0;break;}
    int inspan;
    if(z){ datafree++; inspan=1; }
    else if(qnz<0) inspan=0;
    else { fe lam=fmul(d[qnz],qinv); inspan=1; for(size_t j=0;j<A;j++) if(!feq(d[j],fmul(lam,q[j]))){inspan=0;break;} }
    if(!inspan) bad++;
    dp[kk++]=d;
  }
  // leak dim: rank(span(dp)+Fq) - dim Fq
  dp[kk]=_mm_malloc(A*16,16); memcpy(dp[kk],q,A*16);
  // put q first for stable handling
  fe*tmp=dp[kk]; for(size_t i=kk;i>0;i--) dp[i]=dp[i-1]; dp[0]=tmp;
  int*dep2=malloc((kk+1)*sizeof*dep2);
  size_t dr=echelon(dp,kk+1,A,A,dep2);
  size_t leak=dr-(qnz>=0?1:0);
  int acc=(bad==0);
  int agree=(acc==e_acc)&&(rank==e_rank)&&(ker==e_ker+e_zero)&&(e_acc? leak==0 : leak==e_leak);
  printf("n=%zu N=%zu P=%zu A=%zu | MINE accept=%d rank=%zu kernel=%zu datafree=%zu bad=%zu leak=%zu | E accept=%d rank=%zu kernel=%zu(+%zu zero) bad=%zu leak=%zu | %s",
    n,N,P,A,acc,rank,ker,datafree,bad,leak,e_acc,e_rank,e_ker,e_zero,e_bad,e_leak,agree?"AGREE":"DISAGREE");
  if(msg) printf(" | view-vs-message mismatches=%zu of %zu (zero-block nonzero words %zu)",viewbad,nv,msgbad);
  printf("\n");
  return agree?0:1;
}
