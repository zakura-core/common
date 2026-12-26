// lab.c -- reviewer's independent re-run of three exhaustive claims of l1-lab.md:
//  (1) Proposition X2: all C(32,12) maximal minors of the 32 shell-4 points modulo span(delta_0..delta_3) are nonzero
//  (2) GC-high pairs: points equal on K   (3) dependent triples on K inside the low region rows<32, octets<32
#include "gf.h"
#include <omp.h>
static F V[32][12];
static long dfs(F E[12][12],int*piv,int d,int start){ // returns number of vanishing 12-subsets below this node
  if(d==12) return 0; long z=0;
  for(int i=start;i<=32-12+d;i++){ F v[12]; memcpy(v,V[i],sizeof v);
    for(int r=0;r<d;r++){ F c=v[piv[r]]; F pv=E[r][piv[r]]; for(int k=0;k<12;k++) v[k]=add(mul(pv,v[k]),mul(c,E[r][k])); }
    int p=-1; for(int k=0;k<12;k++) if(!is0(v[k])){p=k;break;}
    if(p<0){ // dependent prefix: every completion vanishes
      long comp=1; int rem=12-d-1, avail=32-i-1; for(int t=0;t<rem;t++) comp=comp*(avail-t)/(t+1); z+=comp; continue; }
    memcpy(E[d],v,sizeof v); piv[d]=p; z+=dfs(E,piv,d+1,i+1); }
  return z; }
int main(int argc,char**argv){
  selftest(); int neg=argc>1;
  F full[256];
  for(int y=0;y<16;y++){cvec(16+y,full);for(int j=0;j<12;j++)V[y][j]=full[4+j]; for(int j=0;j<16;j++) if(!eq(full[j],full[16+j])){puts("shape fail c");return 1;} }
  for(int P=0;P<16;P++){bvec(16+P,full);for(int j=0;j<12;j++)V[16+P][j]=full[4+j]; for(int j=0;j<16;j++) if(!eq(full[j],full[16+j])){puts("shape fail b");return 1;} }
  if(neg){ for(int j=0;j<12;j++) V[31][j]=add(V[3][j],V[17][j]); } // negative control: one point = sum of two others
  long z=0,cnt=0;
  #pragma omp parallel for schedule(dynamic,1) collapse(2) reduction(+:z)
  for(int i0=0;i0<=20;i0++)for(int i1=1;i1<=21;i1++){ if(i1<=i0)continue;
    F E[12][12]; int piv[12]; memcpy(E[0],V[i0],sizeof(F)*12); int p=-1; for(int k=0;k<12;k++)if(!is0(E[0][k])){p=k;break;} piv[0]=p;
    F v[12]; memcpy(v,V[i1],sizeof v); { F c=v[p],pv=E[0][p]; for(int k=0;k<12;k++)v[k]=add(mul(pv,v[k]),mul(c,E[0][k])); }
    int p2=-1; for(int k=0;k<12;k++)if(!is0(v[k])){p2=k;break;} if(p2<0){printf("dependent pair %d %d\n",i0,i1);continue;}
    memcpy(E[1],v,sizeof v); piv[1]=p2; z+=dfs(E,piv,2,i1+1); }
  { long c=1; for(int t=0;t<12;t++) c=c*(32-t)/(t+1); cnt=c; }
  printf("X2%s: %ld maximal minors of the 32 x 12 matrix (shell-4 points mod span(delta_0..3)); vanishing: %ld\n",neg?" NEGATIVE CONTROL":"",cnt,z);
  if(neg) return 0;
  // (2) pairs equal on K: coordinate k=1 is W_0(y)=alpha_y for rows and W_3(8P) for octets (both injective on their kind)
  { int found=0; for(uint32_t P=0;P<(1u<<14);P++){ F W[4]; wvals(fb(8ULL*P),4,W); uint64_t o[2]; _mm_storeu_si128((__m128i*)o,W[3]); if(o[1]==0&&o[0]<65536){ uint32_t y=(uint32_t)o[0];
        F c[256],b[256]; cvec(y,c); bvec(P,b); int same=1; for(int k=0;k<256;k++){ if(k>=16&&k<20)continue; if(!eq(c[k],b[k])){same=0;break;} }
        printf("  pair candidate (coordinate 1 equal): octet %u, row %u : %s on K\n",P,y,same?"EQUAL":"different"); found++; } }
    printf("pairs: %d candidates\n",found); }
  // (3) triples in the low region
  { static F pts[64][252]; for(int i=0;i<64;i++){ if(i<32)cvec(i,full); else bvec(i-32,full); int c=0; for(int k=0;k<256;k++){ if(k>=16&&k<20)continue; pts[i][c++]=full[k]; } }
    long dep=0,tot=0; for(int a=0;a<64;a++)for(int b=a+1;b<64;b++)for(int c=b+1;c<64;c++){ tot++; static F M[3*252]; memcpy(M,pts[a],sizeof(F)*252); memcpy(M+252,pts[b],sizeof(F)*252); memcpy(M+504,pts[c],sizeof(F)*252);
        if(echelon(M,3,252,NULL)<3){ dep++; int al=(a<2&&(b==a+32||c==a+32))||(b<2&&c==b+32); if(!al) printf("  dependent triple without alias pair: %s%d %s%d %s%d\n",a<32?"c":"b",a%32,b<32?"c":"b",b%32,c<32?"c":"b",c%32); } }
    printf("low-region triples (rows<32, octets<32): %ld triples, dependent on K %ld (those not listed contain an alias pair c0=b0 or c1=b1)\n",tot,dep); }
  return 0; }
