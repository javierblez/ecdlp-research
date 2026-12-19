/* Reseed price bench for T-1960: time two-scalar-mul reseed vs jump-table build.
   Args: p b r beta lam Px Py Qx Qy ; prints ns_per_reseed ops_per_reseed ns_per_jump */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <time.h>
typedef uint64_t u64; typedef unsigned __int128 u128;
static u64 Pmod,Rord; static u64 ops;
static inline u64 mulm(u64 a,u64 b,u64 m){ return (u64)((u128)a*b % m); }
static inline u64 addm(u64 a,u64 b,u64 m){ u64 s=a+b; if(s>=m)s-=m; return s; }
static inline u64 subm(u64 a,u64 b,u64 m){ return a>=b?a-b:a+m-b; }
static u64 powm(u64 a,u64 e,u64 m){ u64 r=1; while(e){ if(e&1)r=mulm(r,a,m); a=mulm(a,a,m); e>>=1;} return r; }
typedef struct{ u64 x,y; int inf; } Pt;
static Pt pt_add(Pt A,Pt B){ ops++; if(A.inf)return B; if(B.inf)return A; u64 lam;
  if(A.x==B.x){ if(addm(A.y,B.y,Pmod)==0){Pt R={0,0,1};return R;}
    lam=mulm(mulm(3,mulm(A.x,A.x,Pmod),Pmod),powm(addm(A.y,A.y,Pmod),Pmod-2,Pmod),Pmod);
  } else lam=mulm(subm(B.y,A.y,Pmod),powm(subm(B.x,A.x,Pmod),Pmod-2,Pmod),Pmod);
  u64 x3=subm(subm(mulm(lam,lam,Pmod),A.x,Pmod),B.x,Pmod);
  Pt R={x3,subm(mulm(lam,subm(A.x,x3,Pmod),Pmod),A.y,Pmod),0}; return R; }
static Pt pt_mul(u64 k,Pt A){ Pt R={0,0,1}; while(k){ if(k&1)R=pt_add(R,A); A=pt_add(A,A); k>>=1;} return R; }
static u64 rngs; static inline u64 splitmix(u64 x){ x+=0x9E3779B97F4A7C15ULL; x=(x^(x>>30))*0xBF58476D1CE4E5B9ULL; x=(x^(x>>27))*0x94D049BB133111EBULL; return x^(x>>31); }
static inline u64 nextrand(void){ rngs+=0x9E3779B97F4A7C15ULL; return splitmix(rngs); }
static double now(void){ struct timespec ts; clock_gettime(CLOCK_MONOTONIC,&ts); return ts.tv_sec+ts.tv_nsec*1e-9; }
int main(int argc,char**argv){
  Pmod=strtoull(argv[1],0,10); Rord=strtoull(argv[3],0,10);
  Pt P={strtoull(argv[6],0,10),strtoull(argv[7],0,10),0};
  Pt Q={strtoull(argv[8],0,10),strtoull(argv[9],0,10),0};
  rngs=1960; u64 sink=0; int N=20000; ops=0;
  double t0=now();
  for(int i=0;i<N;i++){ u64 a=nextrand()%Rord,b=nextrand()%Rord;
    Pt S=pt_add(pt_mul(a,P),pt_mul(b,Q)); sink+=S.x; }
  double dt=now()-t0;
  printf("%.1f %.2f %llu\n",dt*1e9/N,(double)ops/N,(unsigned long long)sink);
  return 0;
}
