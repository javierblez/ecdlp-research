/* T-2385 fresh engine: measured non-uniform and noisy side-channel ECDLP calibration.
 * Work unit: EC point additions. No wall-clock claims. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <omp.h>

typedef struct { uint64_t x, y; int inf; } Pt;
static inline uint64_t mulm(uint64_t a, uint64_t b, uint64_t m){ return (uint64_t)(((__uint128_t)a*b)%m); }
static inline uint64_t addm(uint64_t a, uint64_t b, uint64_t m){ uint64_t s=a+b; if(s>=m) s-=m; return s; }
static inline uint64_t subm(uint64_t a, uint64_t b, uint64_t m){ return a>=b ? a-b : a+m-b; }
static uint64_t powm(uint64_t a, uint64_t e, uint64_t m){ uint64_t r=1; a%=m; while(e){ if(e&1) r=mulm(r,a,m); a=mulm(a,a,m); e>>=1; } return r; }
static uint64_t invm(uint64_t a, uint64_t m){ /* extended Euclid, m prime */
  int64_t t=0, nt=1; int64_t r=(int64_t)m, nr=(int64_t)(a%m);
  while(nr){ int64_t q=r/nr; int64_t tmp=t-q*nt; t=nt; nt=tmp; tmp=r-q*nr; r=nr; nr=tmp; }
  if(t<0) t+=(int64_t)m; return (uint64_t)t; }
static Pt ec_add(Pt P, Pt Q, uint64_t p, uint64_t a){
  if(P.inf) return Q; if(Q.inf) return P;
  uint64_t lam;
  if(P.x==Q.x){ if((P.y+Q.y)%p==0) return (Pt){0,0,1};
    lam = mulm(addm(mulm(3,mulm(P.x,P.x,p),p), a, p), invm(addm(P.y,P.y,p),p), p); }
  else lam = mulm(subm(Q.y,P.y,p), invm(subm(Q.x,P.x,p),p), p);
  uint64_t x3 = subm(subm(mulm(lam,lam,p), P.x, p), Q.x, p);
  uint64_t y3 = subm(mulm(lam, subm(P.x,x3,p), p), P.y, p);
  return (Pt){x3,y3,0}; }
static Pt ec_neg(Pt P, uint64_t p){ if(P.inf) return P; return (Pt){P.x, P.y? p-P.y : 0, 0}; }
static Pt ec_mul(uint64_t k, Pt P, uint64_t p, uint64_t a){
  Pt R={0,0,1}; while(k){ if(k&1) R=ec_add(R,P,p,a); P=ec_add(P,P,p,a); k>>=1; } return R; }
static int is_prime(uint64_t n){
  if(n<2) return 0; for(uint64_t q=2;q*q<=n && q<100;q++) if(n%q==0) return n==q;
  uint64_t d=n-1,s=0; while(!(d&1)){d>>=1;s++;}
  uint64_t bases[7]={2,325,9375,28178,450775,9780504,1795265022};
  for(int i=0;i<7;i++){ uint64_t a=bases[i]%n; if(!a) continue; uint64_t x=powm(a,d,n); if(x==1||x==n-1) continue;
    int comp=1; for(uint64_t r=1;r<s;r++){ x=mulm(x,x,n); if(x==n-1){comp=0;break;} } if(comp) return 0; }
  return 1; }
static uint64_t tonelli(uint64_t n, uint64_t p){
  if(n==0) return 0; if(powm(n,(p-1)/2,p)!=1) return UINT64_MAX;
  if(p%4==3) return powm(n,(p+1)/4,p);
  uint64_t q=p-1,s=0; while(!(q&1)){q>>=1;s++;}
  uint64_t z=2; while(powm(z,(p-1)/2,p)!=p-1) z++;
  uint64_t m=s,c=powm(z,q,p),t=powm(n,q,p),r=powm(n,(q+1)/2,p);
  while(t!=1){ uint64_t i=1,tmp=mulm(t,t,p); while(tmp!=1){tmp=mulm(tmp,tmp,p);i++;}
    uint64_t b=powm(c,1ULL<<(m-i-1),p); m=i; c=mulm(b,b,p); t=mulm(t,c,p); r=mulm(r,b,p); }
  return r; }
static uint64_t rng_next(uint64_t *st){ uint64_t z=(*st+=0x9E3779B97F4A7C15ULL); z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL; z=(z^(z>>27))*0x94D049BB133111EBULL; return z^(z>>31); }
static uint64_t rng_mod(uint64_t *st, uint64_t n){ return rng_next(st)%n; }
static double rng_u01(uint64_t *st){ return (rng_next(st)>>11)*(1.0/9007199254740992.0); }
typedef struct { uint64_t key; uint32_t val; int used; } HEnt;
typedef struct { HEnt *e; size_t mask; } HT;
static void ht_init(HT *h, size_t n){ size_t s=1; while(s < 2*n+8) s<<=1; h->e=calloc(s,sizeof(HEnt)); h->mask=s-1; }
static void ht_free(HT *h){ free(h->e); }
static inline uint64_t pkey(Pt P){ return P.inf ? 0ULL : (P.x<<32) ^ (P.y*0x9E3779B97F4A7C15ULL); }
static inline void ht_put(HT *h, uint64_t k, uint32_t v){ size_t i=(k*0x9E3779B97F4A7C15ULL)>>32 & h->mask; while(h->e[i].used && h->e[i].key!=k) i=(i+1)&h->mask; h->e[i].key=k; h->e[i].val=v; h->e[i].used=1; }
static inline int ht_get(HT *h, uint64_t k, uint32_t *v){ size_t i=(k*0x9E3779B97F4A7C15ULL)>>32 & h->mask; while(h->e[i].used){ if(h->e[i].key==k){ *v=h->e[i].val; return 1; } i=(i+1)&h->mask; } return 0; }

typedef struct { int idx, bits; uint64_t p,a,b,r,px,py; } Curve;

static uint64_t prime_order_bsgs(uint64_t p, uint64_t a, Pt P){
  uint64_t bound=(uint64_t)(2.0*sqrt((double)p))+3;
  uint64_t lo=(p+1>bound+2)?(p+1-bound):2, hi=p+1+bound, span=hi-lo+1;
  uint64_t m=(uint64_t)sqrt((double)span)+2;
  HT ht; ht_init(&ht,(size_t)m);
  Pt X={0,0,1};
  for(uint64_t j=0;j<m;j++){ ht_put(&ht,pkey(X),(uint32_t)j); X=ec_add(X,P,p,a); }
  Pt step=X, cur=ec_mul(lo,P,p,a); /* +[m]P so cur=[lo+k*m]P */
  uint64_t found=0; int nf=0;
  for(uint64_t k=0;k<=m+2;k++){
    uint32_t jv;
    if(ht_get(&ht,pkey(cur),&jv)){ uint64_t c=lo+k*m-jv; if(c>=lo&&c<=hi&&is_prime(c)&&ec_mul(c,P,p,a).inf){ if(c!=found){found=c;nf++;} } }
    Pt nc=ec_neg(cur,p);
    if(ht_get(&ht,pkey(nc),&jv)){ uint64_t c=lo+k*m+jv; if(c>=lo&&c<=hi&&is_prime(c)&&ec_mul(c,P,p,a).inf){ if(c!=found){found=c;nf++;} } }
    cur=ec_add(cur,step,p,a);
  }
  ht_free(&ht);
  return (nf==1 && found*found>16*p)?found:0;
}

static Curve gen_curve(int idx, int bits, uint64_t seed){
  uint64_t st=seed;
  uint64_t plo=(1ULL<<(bits-1))+(1ULL<<(bits-3)), phi=(1ULL<<bits)-1000;
  uint64_t p=plo+rng_mod(&st,phi-plo); if(!(p&1)) p++;
  for(;;){
    while(!is_prime(p)) p+=2;
    if(p>=(1ULL<<bits)) p=plo|1ULL;
    for(int t=0;t<30;t++){
      uint64_t a=1+rng_mod(&st,p-1), b=1+rng_mod(&st,p-1);
      uint64_t disc=addm(mulm(4,mulm(a,mulm(a,a,p),p),p), mulm(27,mulm(b,b,p),p), p);
      if(disc==0) continue;
      Pt P={0,0,1};
      for(int q=0;q<40;q++){
        uint64_t x=1+rng_mod(&st,p-1);
        uint64_t rhs=addm(addm(mulm(x,mulm(x,x,p),p), mulm(a,x,p),p), b, p);
        uint64_t y=tonelli(rhs,p);
        if(y!=UINT64_MAX && y!=0){ P=(Pt){x,y,0}; break; }
      }
      if(P.inf) continue;
      uint64_t r=prime_order_bsgs(p,a,P);
      if(r>(1ULL<<(bits-1)) && r<(1ULL<<bits)){
        int ok=1;
        for(int q=0;q<5;q++){
          uint64_t x2=1+rng_mod(&st,p-1);
          uint64_t rhs=addm(addm(mulm(x2,mulm(x2,x2,p),p), mulm(a,x2,p),p), b, p);
          uint64_t y2=tonelli(rhs,p);
          if(y2!=UINT64_MAX && !ec_mul(r,(Pt){x2,y2,0},p,a).inf){ ok=0; break; }
        }
        if(ok) return (Curve){idx,bits,p,a,b,r,P.x,P.y};
      }
    }
    p+=2;
  }
}

static uint64_t solve_bsgs(const Curve *cv, Pt Q, uint64_t *kout){
  Pt P={cv->px,cv->py,0}; if(Q.inf){ *kout=0; return 0; }
  uint64_t m=(uint64_t)sqrt((double)cv->r)+1, adds=0;
  HT ht; ht_init(&ht,(size_t)m);
  Pt X={0,0,1};
  for(uint64_t j=0;j<m;j++){ ht_put(&ht,pkey(X),(uint32_t)j); X=ec_add(X,P,cv->p,cv->a); adds++; }
  Pt step=ec_neg(X,cv->p), cur=Q;
  for(uint64_t k=0;k<=m;k++){
    uint32_t jv;
    if(ht_get(&ht,pkey(cur),&jv)){ uint64_t c=k*m+jv; if(c<cv->r){ Pt chk=ec_mul(c,P,cv->p,cv->a); if(!chk.inf&&chk.x==Q.x&&chk.y==Q.y){ *kout=c; ht_free(&ht); return adds; } } }
    cur=ec_add(cur,step,cv->p,cv->a); adds++;
  }
  fprintf(stderr,"BSGS FAIL\n"); exit(1);
}

static uint64_t solve_rho(const Curve *cv, Pt Q, uint64_t seed, uint64_t *kout){
  Pt P={cv->px,cv->py,0}; if(Q.inf){ *kout=0; return 0; }
  const uint64_t p=cv->p,a=cv->a,r=cv->r;
  uint64_t st=seed^0x517CC1B727220A95ULL;
  Pt Jp[32]; uint64_t Ja[32],Jb[32];
  for(int j=0;j<32;j++){ Ja[j]=1+rng_mod(&st,r-1); Jb[j]=1+rng_mod(&st,r-1); Jp[j]=ec_add(ec_mul(Ja[j],P,p,a),ec_mul(Jb[j],Q,p,a),p,a); }
  uint64_t adds=0;
  for(int rs=0;rs<20;rs++){
    uint64_t ca=1+rng_mod(&st,r-1), cb=1+rng_mod(&st,r-1);
    Pt cur=ec_add(ec_mul(ca,P,p,a),ec_mul(cb,Q,p,a),p,a), tort=cur;
    uint64_t ta=ca,tb=cb,power=1,lam=0;
    for(uint64_t st=0; st<50000000ULL; st++){
      int j=(int)((cur.inf?0ULL:(cur.x*0x9E3779B97F4A7C15ULL>>59))&31ULL);
      cur=ec_add(cur,Jp[j],p,a); ca=addm(ca,Ja[j],r); cb=addm(cb,Jb[j],r); adds++; lam++;
      if(cur.inf==tort.inf && (cur.inf||(cur.x==tort.x&&cur.y==tort.y))){
        if(cb!=tb){ uint64_t krec=mulm(subm(ta,ca,r),invm(subm(cb,tb,r),r),r); Pt chk=ec_mul(krec,P,p,a); if(!chk.inf&&chk.x==Q.x&&chk.y==Q.y){ *kout=krec; return adds; } }
        break;
      }
      if(lam==power){ tort=cur; ta=ca; tb=cb; power<<=1; lam=0; }
    }
  }
  fprintf(stderr,"RHO FAIL\n"); exit(1);
}

static uint64_t solve_priority_bsgs(const Curve *cv, Pt Q, uint64_t *kout){
  Pt P={cv->px,cv->py,0}; if(Q.inf){ *kout=0; return 0; }
  const uint64_t p=cv->p,a=cv->a,r=cv->r;
  uint64_t adds=0, lo=1, width=64, m_max=(uint64_t)sqrt((double)r)+2;
  HT ht; ht_init(&ht,(size_t)m_max);
  uint64_t baby_built=0; Pt baby_cur={0,0,1};
  while(lo<r){
    uint64_t hi=lo+width; if(hi>r) hi=r;
    uint64_t w=hi-lo, m=(uint64_t)sqrt((double)w)+1;
    while(baby_built<m){ ht_put(&ht,pkey(baby_cur),(uint32_t)baby_built); baby_cur=ec_add(baby_cur,P,p,a); baby_built++; adds++; }
    Pt step=ec_neg(ec_mul(m,P,p,a),p); adds+=(uint64_t)(64-__builtin_clzll(m));
    Pt cur=ec_add(Q,ec_neg(ec_mul(lo,P,p,a),p),p,a); adds+=(lo>1?(uint64_t)(64-__builtin_clzll(lo)):1);
    uint64_t ng=(w+m-1)/m;
    for(uint64_t k=0;k<ng;k++){
      uint32_t jv;
      if(ht_get(&ht,pkey(cur),&jv)){ if(jv<m){ uint64_t c=lo+k*m+jv; if(c<r){ Pt chk=ec_mul(c,P,p,a); if(!chk.inf&&chk.x==Q.x&&chk.y==Q.y){ *kout=c; ht_free(&ht); return adds; } } } }
      cur=ec_add(cur,step,p,a); adds++;
    }
    lo=hi; width*=4;
  }
  fprintf(stderr,"PRIORITY FAIL\n"); exit(1);
}

static uint64_t solve_bsc4_bsgs(const Curve *cv, Pt Q, int y_obs, uint64_t *kout){
  Pt P={cv->px,cv->py,0}; if(Q.inf){ *kout=0; return 0; }
  const uint64_t p=cv->p,a=cv->a,r=cv->r;
  uint64_t adds=0;
  Pt smallP[17]; smallP[0]=(Pt){0,0,1};
  for(int i=1;i<=16;i++){ smallP[i]=ec_add(smallP[i-1],P,p,a); adds++; }
  Pt P16=smallP[16];
  uint64_t r16=(r+15)/16, m=(uint64_t)sqrt((double)r16)+1;
  HT ht; ht_init(&ht,(size_t)m);
  Pt X={0,0,1};
  for(uint64_t j=0;j<m;j++){ ht_put(&ht,pkey(X),(uint32_t)j); X=ec_add(X,P16,p,a); adds++; }
  Pt step=ec_neg(X,p);
  int order[16], no=0;
  for(int d=0;d<=4;d++) for(int c=0;c<16;c++) if(__builtin_popcount((unsigned)(c^y_obs))==d) order[no++]=c;
  for(int oi=0;oi<16;oi++){
    int c=order[oi];
    Pt cur=ec_add(Q,ec_neg(smallP[c],p),p,a); adds++;
    for(uint64_t k=0;k<=m;k++){
      uint32_t jv;
      if(ht_get(&ht,pkey(cur),&jv)){ uint64_t cand=16ULL*(k*m+jv)+(uint64_t)c; if(cand<r){ Pt chk=ec_mul(cand,P,p,a); if(!chk.inf&&chk.x==Q.x&&chk.y==Q.y){ *kout=cand; ht_free(&ht); return adds; } } }
      cur=ec_add(cur,step,p,a); adds++;
    }
  }
  fprintf(stderr,"BSC4 FAIL\n"); exit(1);
}
static const int WIDTHS[4]={20,24,28,32};
static const char *RNAMES[10]={"uniform_bsgs","uniform_rho","heavy_p25","heavy_p50","geom_r04","zipf_060","bsc4_e00","bsc4_e05","bsc4_e15","bsc4_e30"};
typedef struct { int ci,reg,tr,atom,yobs; uint64_t kt,kr,adds; } Row;

int main(int argc,char**argv){
  if(argc<3){ fprintf(stderr,"usage: %s curves.tsv rows.tsv\n",argv[0]); return 1; }
  Curve cv[16];
  for(int i=0;i<16;i++){
    int bits=WIDTHS[i/4];
    cv[i]=gen_curve(i,bits,0x2385F00D00000000ULL ^ ((uint64_t)i<<32) ^ (uint64_t)bits);
    fprintf(stderr,"curve %d bits=%d p=%llu r=%llu\n",i,bits,(unsigned long long)cv[i].p,(unsigned long long)cv[i].r);
  }
  FILE *fc=fopen(argv[1],"w");
  fprintf(fc,"ci\tbits\tp\ta\tb\tr\tpx\tpy\n");
  for(int i=0;i<16;i++) fprintf(fc,"%d\t%d\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\n",i,cv[i].bits,(unsigned long long)cv[i].p,(unsigned long long)cv[i].a,(unsigned long long)cv[i].b,(unsigned long long)cv[i].r,(unsigned long long)cv[i].px,(unsigned long long)cv[i].py);
  fclose(fc);
  const int NT=60, NR=10, NJ=16*NR*NT;
  Row *rows=calloc(NJ,sizeof(Row));
  #pragma omp parallel for schedule(dynamic,4)
  for(int idx=0;idx<NJ;idx++){
    int ci=idx/(NR*NT), rem=idx%(NR*NT), reg=rem/NT, tr=rem%NT;
    const Curve *c=&cv[ci];
    Pt P={c->px,c->py,0};
    uint64_t seed=0x2385BEEF00000000ULL ^ ((uint64_t)ci<<24) ^ ((uint64_t)reg<<16) ^ (uint64_t)tr;
    uint64_t st=seed;
    uint64_t kt=1; int atom=0, yobs=-1;
    uint64_t x0=(uint64_t)((double)c->r*0.3141592653589793); if(x0<1) x0=1;
    if(reg==0||reg==1||reg>=6){
      uint64_t ust=0x2385AAAA00000000ULL ^ ((uint64_t)ci<<24) ^ (uint64_t)tr;
      kt=1+rng_mod(&ust,c->r-1);
    } else if(reg==2||reg==3){
      double p0=(reg==2)?0.25:0.50;
      if(rng_u01(&st)<p0){ kt=x0; atom=1; }
      else { do { kt=1+rng_mod(&st,c->r-1); } while(kt==x0); }
    } else if(reg==4){
      double q=pow((double)c->r,-0.40), l1=log(1.0-q);
      for(;;){ double u=rng_u01(&st); if(u<=0) u=1e-16; double kf=1.0+floor(log(u)/l1); if(kf>=1.0&&kf<(double)c->r){ kt=(uint64_t)kf; break; } }
    } else {
      double r04=pow((double)c->r,0.4);
      for(;;){ double u=rng_u01(&st); double x=pow(1.0+u*(r04-1.0),2.5); uint64_t k=(uint64_t)floor(x); if(k<1) k=1; if(k>=c->r) continue;
        double pp=(pow((double)(k+1),0.4)-pow((double)k,0.4))/0.4, pt=pow((double)k,-0.6);
        if(rng_u01(&st)*1.26*pp<=pt){ kt=k; break; } }
    }
    Pt Q=ec_mul(kt,P,c->p,c->a);
    uint64_t kr=0, adds=0;
    if(reg==0) adds=solve_bsgs(c,Q,&kr);
    else if(reg==1) adds=solve_rho(c,Q,seed,&kr);
    else if(reg==2||reg==3){
      Pt Px0=ec_mul(x0,P,c->p,c->a);
      if(!Q.inf&&Q.x==Px0.x&&Q.y==Px0.y){ kr=x0; adds=1; }
      else adds=1+solve_rho(c,Q,seed,&kr);
    } else if(reg==4||reg==5) adds=solve_priority_bsgs(c,Q,&kr);
    else {
      double eps=(reg==6)?0.0:(reg==7?0.05:(reg==8?0.15:0.30));
      int tlsb=(int)(kt&15ULL), fm=0;
      for(int bit=0;bit<4;bit++) if(rng_u01(&st)<eps) fm|=(1<<bit);
      yobs=tlsb^fm;
      adds=solve_bsc4_bsgs(c,Q,yobs,&kr);
    }
    if(kr!=kt){ fprintf(stderr,"MISMATCH ci=%d reg=%d tr=%d kt=%llu kr=%llu\n",ci,reg,tr,(unsigned long long)kt,(unsigned long long)kr); exit(2); }
    rows[idx]=(Row){ci,reg,tr,atom,yobs,kt,kr,adds};
  }
  FILE *fr=fopen(argv[2],"w");
  fprintf(fr,"ci\treg\ttr\tatom\tyobs\tkt\tkr\tadds\n");
  for(int i=0;i<NJ;i++) fprintf(fr,"%d\t%d\t%d\t%d\t%d\t%llu\t%llu\t%llu\n",rows[i].ci,rows[i].reg,rows[i].tr,rows[i].atom,rows[i].yobs,(unsigned long long)rows[i].kt,(unsigned long long)rows[i].kr,(unsigned long long)rows[i].adds);
  fclose(fr);
  return 0;
}
