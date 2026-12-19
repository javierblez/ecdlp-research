// Fresh C reimplementation of the S-02589 scalar-class G6 model spec for T-2029.
// Classes: mu6 orbits in Z_r, canonical = min numeric orbit representative.
// Natural index: splitmix64-style mix64(canonical) mod J (J power of two).
// Escape: on repeat at lag 2..12 in detection history, forced index =
// (last used index + 1) mod J, history resets to escape source state.
// Detector (new): canonical sequence P-periodic for >=3P consecutive additions,
// P in 1..64 recorded (13..64 is the T-2029 extension; <=12 kept as baseline).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include "curves2029.h"
static const uint64_t M1=0x9e3779b97f4a7c15ULL,M2=0xd1b54a32d192ed03ULL,
 M3=0x94d049bb133111ebULL,M4=0xbf58476d1ce4e5b9ULL,M5=0xdb4f0b9175ae2165ULL,
 M6=0xa0761d6478bd642fULL,CA_CONST=0x63615f73656564ULL,CB_CONST=0x63625f73656564ULL;
static inline uint64_t mix64(uint64_t z){z+=M1;z=(z^(z>>30))*M4;z=(z^(z>>27))*M3;return z^(z>>31);}
static inline uint64_t mulm(uint64_t a,uint64_t b,uint64_t r){return (uint64_t)((unsigned __int128)a*b%r);}
static inline uint64_t canon(uint64_t s,uint64_t r,uint64_t lam,uint64_t lam2){
 uint64_t a=mulm(s,lam,r),b=mulm(s,lam2,r);
 uint64_t m=s? (s<r-s?s:r-s):0, na=a?(a<r-a?a:r-a):0, nb=b?(b<r-b?b:r-b):0;
 if(na<m)m=na; if(nb<m)m=nb; return m;}
static inline uint64_t rotl(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
// args: curve J table steps ; prints lag2 escapes lag2_4m esc_4m lag2_200k esc_200k
// detP_le12 detStep_le12 detP_13_64 detStep_13_64 detP_any detStep_any
int main(int argc,char**argv){
 int curve=atoi(argv[1]); int J=atoi(argv[2]); int table=atoi(argv[3]);
 long long steps=atoll(argv[4]);
 uint64_t seed=19562026ULL;
 uint64_t r=CURVE_R[curve], lam=CURVE_LAM[curve], lam2=mulm(lam,lam,r);
 uint64_t base=seed ^ ((uint64_t)(curve+1)*M1) ^ ((uint64_t)J*M2) ^ ((uint64_t)(table+1)*M3);
 uint64_t ca=mix64(base^CA_CONST), cb=mix64(rotl(base,23)^CB_CONST);
 uint64_t offs[256];
 for(int j=0;j<J;j++){uint64_t h1=mix64(ca^((uint64_t)(j+1)*M5));
  uint64_t h2=mix64(cb^((uint64_t)(j+1)*M6)); uint64_t v=(h1^h2)%r; offs[j]=v?v:1;}
 uint64_t s0raw=mix64(ca^rotl(cb,17)^0x5354415254ULL); // start_id=0
 uint64_t s=canon(1+(s0raw%(r-1)),r,lam,lam2);
 uint64_t hist[12]={0}; int hist_len=0; int last_idx=0;
 uint64_t lag2=0,esc=0,lag2_4m=0,esc_4m=0,lag2_200k=0,esc_200k=0;
 uint64_t recent[65]={0}; int rec_len=0; uint32_t match_run[65]={0};
 int detP12=0,detP1364=0,detPany=0; long long detS12=0,detS1364=0,detSany=0;
 for(long long step=1;step<=steps;step++){
  int lim=hist_len<12?hist_len:12, found=0;
  for(int l=2;l<=lim;l++) if(hist[l-1]==s){found=l;break;}
  int idx;
  if(found){idx=(last_idx+1)&(J-1); esc++; if(found==2)lag2++;}
  else idx=(int)(mix64(s)&(uint64_t)(J-1));
  uint64_t sum = s>=r-offs[idx] ? s-(r-offs[idx]) : s+offs[idx];
  uint64_t next=canon(sum,r,lam,lam2);
  if(found){hist_len=1;hist[0]=s;}
  else{int nl=hist_len<12?hist_len+1:12;
   for(int k=nl-1;k>=1;k--)hist[k]=hist[k-1]; hist[0]=s; hist_len=nl;}
  last_idx=idx; s=next;
  int shift=rec_len<65?rec_len:64;
  for(int k=shift;k>=1;k--)recent[k]=recent[k-1];
  recent[0]=s; if(rec_len<65)rec_len++;
  for(int p=1;p<=64;p++){
   if(rec_len>p && recent[0]==recent[p]){
    if(++match_run[p]>=(uint32_t)(3*p)){
     if(!detPany){detPany=p;detSany=step;}
     if(p<=12 && !detP12){detP12=p;detS12=step;}
     if(p>=13 && !detP1364){detP1364=p;detS1364=step;}
    }
   } else match_run[p]=0;
  }
  if(step==200000){lag2_200k=lag2;esc_200k=esc;}
  if(step==4000000){lag2_4m=lag2;esc_4m=esc;}
 }
 printf("%llu %llu %llu %llu %llu %llu %d %lld %d %lld %d %lld\n",
  (unsigned long long)lag2,(unsigned long long)esc,
  (unsigned long long)lag2_4m,(unsigned long long)esc_4m,
  (unsigned long long)lag2_200k,(unsigned long long)esc_200k,
  detP12,detS12,detP1364,detS1364,detPany,detSany);
 return 0;}
