// Reviewer's exact rank check on a harness dump (own GF(2^128) arithmetic, own elimination).
// Reads HNKX4 dump: recomputes rank(VG) and d_x = rank[VG;R_xG]-rank(VG) for every probe row by exact elimination.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <wmmintrin.h>
#include <emmintrin.h>
typedef __m128i f;
static inline f mul(f a, f b){
  __m128i lo=_mm_clmulepi64_si128(a,b,0x00), hi=_mm_clmulepi64_si128(a,b,0x11);
  __m128i m=_mm_xor_si128(_mm_clmulepi64_si128(a,b,0x10),_mm_clmulepi64_si128(a,b,0x01));
  lo=_mm_xor_si128(lo,_mm_slli_si128(m,8)); hi=_mm_xor_si128(hi,_mm_srli_si128(m,8));
  // reduce: x^128 = 0x87
  __m128i p=_mm_set_epi64x(0,0x87);
  __m128i t=_mm_clmulepi64_si128(hi,p,0x01);           // hi.high * 0x87 -> up to 72 bits, at offset 64
  lo=_mm_xor_si128(lo,_mm_slli_si128(t,8));
  hi=_mm_xor_si128(hi,_mm_srli_si128(t,8));            // spill into hi.low
  t=_mm_clmulepi64_si128(hi,p,0x00);                   // hi.low * 0x87
  return _mm_xor_si128(lo,t);
}
static inline int isz(f a){ return _mm_movemask_epi8(_mm_cmpeq_epi8(a,_mm_setzero_si128()))==0xffff; }
static f bitmul(f a,f b){ // slow reference
  unsigned __int128 x,y,r=0; memcpy(&x,&a,16); memcpy(&y,&b,16);
  for(int i=0;i<128;i++){ if((y>>i)&1) r^=x; int c=(int)(x>>127); x<<=1; if(c) x^=0x87; }
  f o; memcpy(&o,&r,16); return o; }
static f inv(f a){ // a^(2^128-2)
  f r=_mm_set_epi64x(0,1), s=a;
  for(int i=1;i<128;i++){ s=mul(s,s); r=mul(r,s);} return r; }
static uint64_t ru(FILE*fp){ uint64_t u; if(fread(&u,8,1,fp)!=1){fprintf(stderr,"eof\n");exit(1);} return u; }
int main(int argc,char**argv){
  // self test
  { uint64_t s=88172645463325252ULL; for(int k=0;k<2000;k++){ uint64_t v[4]; for(int i=0;i<4;i++){ s^=s<<13; s^=s>>7; s^=s<<17; v[i]=s; }
      f a=_mm_set_epi64x(v[0],v[1]), b=_mm_set_epi64x(v[2],v[3]); f x=mul(a,b), y=bitmul(a,b);
      if(!isz(_mm_xor_si128(x,y))){ printf("SELFTEST FAIL\n"); return 1; }
      if(!isz(a)){ f o=mul(a,inv(a)); if(!isz(_mm_xor_si128(o,_mm_set_epi64x(0,1)))){ printf("INV FAIL\n"); return 1; } } } }
  FILE*fp=fopen(argv[1],"rb"); char mg[8]; fread(mg,8,1,fp);
  uint64_t h[13]; for(int i=0;i<13;i++) h[i]=ru(fp);
  uint64_t plog=h[0], data=h[3], pads=h[4], start=h[5], fb=h[6], nf=h[12];
  printf("magic %.5s packed_log %lu lanes %lu/%lu data %lu pads %lu start %lu first_block %lu final_lanes %lu rows %lu/%lu pins %lu/%lu folds %lu:",mg,plog,h[1],h[2],data,pads,start,fb,h[7],h[8],h[9],h[10],h[11],nf);
  for(uint64_t i=0;i<nf;i++) printf(" %lu",ru(fp)); printf("\n");
  uint64_t nm=ru(fp); 
  // mixer sanity: positions cover [fb, words) once, pad%128 != pos%128, injective per lane, pad<pads
  uint64_t words=1ULL<<plog; unsigned char*seen=calloc(words,1); int bad=0; 
  unsigned char*used=calloc(128*pads,1);
  for(uint64_t i=0;i<nm;i++){ uint64_t pos=ru(fp), pad=ru(fp); f sc; fread(&sc,16,1,fp);
    if(pos<fb||pos>=words||seen[pos]||pad>=pads||pad%128==pos%128||isz(sc)||used[(pos%128)*pads+pad]) bad++; seen[pos]=1; used[(pos%128)*pads+pad]=1; }
  printf("mixer entries %lu (expected %lu) violations %d\n",nm,words-fb,bad);
  fseek(fp,16*(words-start),SEEK_CUR); // q
  uint64_t nc=ru(fp); fseek(fp,16*nc,SEEK_CUR);
  uint64_t np0=ru(fp); uint64_t*i0=malloc(8*np0); for(uint64_t i=0;i<np0;i++) i0[i]=ru(fp);
  uint64_t np1=ru(fp); for(uint64_t i=0;i<np1;i++) ru(fp);
  uint64_t nr=ru(fp), prank=ru(fp);
  printf("challenges %lu positions %lu/%lu view rows %lu harness pad_rank %lu\n",nc,np0,np1,nr,prank);
  f*M=aligned_alloc(16,16*(nr+16)*pads); if(fread(M,16,nr*pads,fp)!=nr*pads){printf("short\n");return 1;}
  // echelon: rows kept in E with pivot columns
  int*piv=malloc(sizeof(int)*(nr+16)); uint64_t rank=0;
  for(uint64_t r=0;r<nr;r++){
    f*row=M+r*pads;
    for(uint64_t e=0;e<rank;e++){ f c=row[piv[e]]; if(isz(c)) continue; f*er=M+e*pads; for(uint64_t k=piv[e];k<pads;k++) row[k]=_mm_xor_si128(row[k],mul(c,er[k])); }
    uint64_t p=0; while(p<pads&&isz(row[p])) p++;
    if(p==pads) continue;
    f iv=inv(row[p]); f*dst=M+rank*pads; for(uint64_t k=0;k<pads;k++) dst[k]=mul(iv,row[k]); 
    // note: pivots not sorted; full reduction against earlier rows uses piv order, fine since each echelon row has zeros at earlier pivots? ensure:
    piv[rank++]=p;
  }
  printf("exact rank(VG) = %lu  (harness %lu) %s\n",rank,prank,rank==prank?"AGREE":"DISAGREE");
  int hist[40]={0}, dis=0, minD=99;
  for(int level=0;level<2;level++){
    uint64_t npr=ru(fp); uint64_t lanes=1ULL<<h[1+level];
    for(uint64_t q=0;q<npr;q++){
      uint64_t p=ru(fp), hr=ru(fp), cl=ru(fp);
      f*R=M+rank*pads; if(fread(R,16,lanes*pads,fp)!=lanes*pads){printf("short probe\n");return 1;}
      if(level==1) continue;
      uint64_t rk=rank;
      for(uint64_t r=0;r<lanes;r++){
        f*row=R+r*pads;
        for(uint64_t e=0;e<rk;e++){ f c=row[piv[e]]; if(isz(c)) continue; f*er=M+e*pads; for(uint64_t k=0;k<pads;k++) row[k]=_mm_xor_si128(row[k],mul(c,er[k])); }
        uint64_t pp=0; while(pp<pads&&isz(row[pp])) pp++;
        if(pp==pads) continue;
        f iv=inv(row[pp]); f*dst=M+rk*pads; for(uint64_t k=0;k<pads;k++) dst[k]=mul(iv,row[k]); piv[rk++]=pp;
      }
      int d=rk-rank; int opened=0; for(uint64_t i=0;i<np0;i++) if(i0[i]==p) opened=1;
      if(!opened){ hist[d]++; if(d<minD) minD=d; if((uint64_t)d!=hr) {dis++; printf("  row %lu exact d=%d harness %lu class %lu\n",p,d,hr,cl);} }
      else printf("  opened probe %lu exact d=%d harness %lu\n",p,d,hr);
    }
  }
  printf("level-0 unopened probes: min d_x %d, disagreements with harness %d; histogram:",minD,dis);
  for(int d=0;d<=16;d++) if(hist[d]) printf(" d=%d:%d",d,hist[d]); printf("\n");
  return 0;
}
