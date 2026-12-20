// T-2349 scalar-class Pollard rho, W=16 DP-continuing walkers sharing one
// DP table (scalar analogue of the T-1580 EC engine). State s=a+b*n mod r.
// mode 0 plain: index/DP on s. mode 1 negation: index/DP on canonical
// class rep min(s,r-s), coefficients sign-flipped when s>r/2.
// Lag-2/3/4 rep repeats counted, escaped by index+1. Per-walker cap
// sqrt(r) steps then restart (capped trail); global cap 8*sqrt(r).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
static uint64_t Rmod;
static inline uint64_t addmod(uint64_t a,uint64_t b){uint64_t s=a+b;if(s>=Rmod)s-=Rmod;return s;}
static uint64_t splitmix64(uint64_t x){
    x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);
}
static uint64_t modinv(uint64_t a,uint64_t mod){
    int64_t t=0,newt=1;uint64_t r=mod,newr=a;
    while(newr){uint64_t q=r/newr;int64_t tmp=(int64_t)((__int128)t-(__int128)q*newt);
        t=newt;newt=tmp;uint64_t tmp2=r-q*newr;r=newr;newr=tmp2;}
    if(t<0)t+=(int64_t)mod;return (uint64_t)t;
}
#define W 16
typedef struct{uint64_t s,a,b,rng,hist[4],steps;} Walker;
static uint64_t Ntarget;
static void start_walker(Walker*w){
    w->a=1+splitmix64(w->rng+=0x9e3779b97f4a7c15ULL)%(Rmod-2);
    w->b=1+splitmix64(w->rng+=0x9e3779b97f4a7c15ULL)%(Rmod-2);
    w->s=(uint64_t)(((unsigned __int128)w->a+(unsigned __int128)w->b*Ntarget)%Rmod);
    w->steps=0;
    for(int i=0;i<4;i++)w->hist[i]=UINT64_MAX;
}
typedef struct{uint64_t key,a,b;} DPEnt;
int main(int argc,char**argv){
    // r n seed J mode db
    if(argc!=7){fprintf(stderr,"argc %d\n",argc);return 2;}
    Rmod=strtoull(argv[1],0,10);
    Ntarget=strtoull(argv[2],0,10);
    uint64_t seed=strtoull(argv[3],0,10);
    int J=atoi(argv[4]); int mode=atoi(argv[5]); int db=atoi(argv[6]);
    int logJ=0; while((1<<logJ)<J)logJ++;
    uint64_t *JA=malloc(J*sizeof(uint64_t)),*JB=malloc(J*sizeof(uint64_t)),*JD=malloc(J*sizeof(uint64_t));
    for(int j=0;j<J;j++){
        uint64_t s=splitmix64(seed^(0x4a554d50ULL+(uint64_t)j*0x100000001b3ULL));
        JA[j]=1+splitmix64(s)%(Rmod-2);
        JB[j]=1+splitmix64(s^0xabcdefULL)%(Rmod-2);
        JD[j]=(uint64_t)(((unsigned __int128)JA[j]+(unsigned __int128)JB[j]*Ntarget)%Rmod);
    }
    Walker ws[W];
    for(int i=0;i<W;i++){ws[i].rng=splitmix64(seed^(0x57414c4bULL+(uint64_t)i*0x9e3779b97f4a7c15ULL));start_walker(&ws[i]);}
    int dpsz=1<<18; DPEnt*dp=calloc(dpsz,sizeof(DPEnt));
    uint64_t dpmask=(1ULL<<db)-1;
    double sqrtr=sqrt((double)Rmod);
    uint64_t walker_cap=(uint64_t)sqrtr, global_cap=(uint64_t)(8.0*sqrtr);
    uint64_t steps=0,dps=0,useless=0,lag2=0,lag3=0,lag4=0,capped=0,restarts=0;
    int trapped=0,found=0,k_ok=0;
    while(!found && steps<global_cap){
        for(int i=0;i<W && !found;i++){
            Walker*w=&ws[i];
            if(mode==1 && w->s>Rmod-w->s){ w->s=Rmod-w->s; w->a=w->a?Rmod-w->a:0; w->b=w->b?Rmod-w->b:0; }
            uint64_t rep=w->s;
            int cyc=0;
            if(w->hist[1]==rep){lag2++;cyc=1;}
            else if(w->hist[2]==rep){lag3++;cyc=1;}
            else if(w->hist[3]==rep){lag4++;cyc=1;}
            if((rep&dpmask)==0){
                dps++;
                uint64_t h=splitmix64(rep^0x4450ULL)&(dpsz-1);
                while(dp[h].key!=0 && dp[h].key!=rep+1)h=(h+1)&(dpsz-1);
                if(dp[h].key==0){dp[h].key=rep+1;dp[h].a=w->a;dp[h].b=w->b;}
                else if(dp[h].a==w->a && dp[h].b==w->b){useless++;}
                else{
                    uint64_t dbb=(w->b>=dp[h].b)?w->b-dp[h].b:w->b+Rmod-dp[h].b;
                    if(dbb==0){useless++;}
                    else{
                        uint64_t da=(dp[h].a>=w->a)?dp[h].a-w->a:dp[h].a+Rmod-w->a;
                        uint64_t k=(uint64_t)(((unsigned __int128)da*modinv(dbb,Rmod))%Rmod);
                        found=1;k_ok=(k==Ntarget);
                        break;
                    }
                }
            }
            uint64_t idx=splitmix64(rep^0x9E3779B97F4A7C15ULL)>>(64-logJ);
            if(cyc)idx=(idx+1)&(uint64_t)(J-1);
            w->hist[3]=w->hist[2];w->hist[2]=w->hist[1];w->hist[1]=w->hist[0];w->hist[0]=rep;
            w->a=addmod(w->a,JA[idx]); w->b=addmod(w->b,JB[idx]); w->s=addmod(w->s,JD[idx]);
            w->steps++; steps++;
            if(w->steps>=walker_cap){capped++;restarts++;start_walker(w);}
        }
    }
    if(!found)trapped=1;
    printf("{\"steps\":%llu,\"dps\":%llu,\"useless\":%llu,\"lag2\":%llu,\"lag3\":%llu,\"lag4\":%llu,\"capped\":%llu,\"trapped\":%d,\"found\":%d,\"k_ok\":%d}\n",
        (unsigned long long)steps,(unsigned long long)dps,(unsigned long long)useless,
        (unsigned long long)lag2,(unsigned long long)lag3,(unsigned long long)lag4,
        (unsigned long long)capped,trapped,found,k_ok);
    return 0;
}
