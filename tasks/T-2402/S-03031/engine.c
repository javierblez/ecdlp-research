#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <omp.h>

typedef struct { uint64_t x, y; int inf; } Pt;
static inline uint64_t mulm(uint64_t a, uint64_t b, uint64_t m){ return (uint64_t)(((__uint128_t)a*b)%m); }
static inline uint64_t addm(uint64_t a, uint64_t b, uint64_t m){ uint64_t s=a+b; if(s>=m) s-=m; return s; }
static inline uint64_t subm(uint64_t a, uint64_t b, uint64_t m){ return a>=b ? a-b : a+m-b; }
static uint64_t powm(uint64_t a, uint64_t e, uint64_t m){ uint64_t r=1; a%=m; while(e){ if(e&1) r=mulm(r,a,m); a=mulm(a,a,m); e>>=1; } return r; }
static uint64_t invm(uint64_t a, uint64_t m){
  int64_t t=0, nt=1; int64_t r=(int64_t)m, nr=(int64_t)(a%m);
  while(nr){ int64_t q=r/nr; int64_t tmp=t-q*nt; t=nt; nt=tmp; tmp=r-q*nr; r=nr; nr=tmp; }
  if(t<0) t+=(int64_t)m; return (uint64_t)t; }
static __thread uint64_t g_adds = 0;
static __thread int g_tag = 0;
static Pt ec_add(Pt P, Pt Q, uint64_t p, uint64_t a){
  if(P.inf) return Q; if(Q.inf) return P;
  uint64_t lam;
  if(P.x==Q.x){ if((P.y+Q.y)%p==0) return (Pt){0,0,1};
    lam = mulm(addm(mulm(3,mulm(P.x,P.x,p),p), a, p), invm(addm(P.y,P.y,p),p), p); }
  else lam = mulm(subm(Q.y,P.y,p), invm(subm(Q.x,P.x,p),p), p);
  uint64_t x3 = subm(subm(mulm(lam,lam,p), P.x, p), Q.x, p);
  uint64_t y3 = subm(mulm(lam, subm(P.x,x3,p), p), P.y, p);
  g_adds++;
  return (Pt){x3,y3,0}; }
static Pt ec_neg(Pt P, uint64_t p){ if(P.inf) return P; return (Pt){P.x, P.y? p-P.y : 0, 0}; }
static Pt ec_mul(uint64_t k, Pt P, uint64_t p, uint64_t a){
  Pt R={0,0,1}; while(k){ if(k&1) R=ec_add(R,P,p,a); P=ec_add(P,P,p,a); k>>=1; } return R; }
static __thread uint64_t st;
static uint64_t rnext(void){ uint64_t z=(st+=0x9E3779B97F4A7C15ULL); z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL; z=(z^(z>>27))*0x94D049BB133111EBULL; return z^(z>>31); }
static uint64_t rmod(uint64_t n){ return rnext()%n; }

/* Pollard rho with J=32 jump table and Brent cycle detection, group order ord */
static uint64_t rho(Pt P, Pt Q, uint64_t p, uint64_t a, uint64_t ord, uint64_t seed, uint64_t *adds_out, uint64_t *walk_out){
  uint64_t a0 = g_adds; uint64_t wsteps = 0;
  st = seed ^ 0x517CC1B727220A95ULL;
  Pt Jp[32]; uint64_t Ja[32], Jb[32];
  for(int j=0;j<32;j++){
    Ja[j]=1+rmod(ord-1); Jb[j]=1+rmod(ord-1);
    Jp[j]=ec_add(ec_mul(Ja[j],P,p,a), ec_mul(Jb[j],Q,p,a), p, a);
  }
  for(int rs=0; rs<30; rs++){
    uint64_t ca=1+rmod(ord-1), cb=1+rmod(ord-1);
    Pt cur=ec_add(ec_mul(ca,P,p,a), ec_mul(cb,Q,p,a), p, a), tort=cur;
    uint64_t ta=ca, tb=cb, power=1, lam=0;
    for(uint64_t stp=0; stp<50000000ULL; stp++){
      int j=(int)((cur.inf?0ULL:(cur.x*0x9E3779B97F4A7C15ULL>>59))&31ULL);
      cur=ec_add(cur,Jp[j],p,a); ca=addm(ca,Ja[j],ord); cb=addm(cb,Jb[j],ord); lam++; wsteps++;
      if(cur.inf==tort.inf && (cur.inf||(cur.x==tort.x&&cur.y==tort.y))){
        if(cb!=tb){
          uint64_t den=subm(cb,tb,ord), num=subm(ta,ca,ord);
          uint64_t g=den, h=ord; while(h){ uint64_t t=g%h; g=h; h=t; }
          if(num % g == 0){
            uint64_t den2=den/g, num2=num/g, ord2=ord/g;
            uint64_t x0=mulm(num2, invm(den2,ord2), ord2);
            for(uint64_t k=0;k<g;k++){
              uint64_t cand=x0+k*ord2;
              Pt chk=ec_mul(cand,P,p,a);
              if(!chk.inf && chk.x==Q.x && chk.y==Q.y){ *adds_out = g_adds - a0; *walk_out = wsteps; return cand; }
            }
          }
        }
        break;
      }
      if(lam==power){ tort=cur; ta=ca; tb=cb; power<<=1; lam=0; }
    }
  }
  fprintf(stderr,"RHO FAIL ord=%llu p=%llu tag=%d\n",(unsigned long long)ord,(unsigned long long)p,g_tag); exit(1);
}

typedef struct { int ci, h, bits; uint64_t p,a,b,r,px,py; } Curve;
typedef struct { int ci, tr; uint64_t x, xf, xp, af, ap, wf, wp; } Row;

int main(void){
  FILE *fc=fopen("curves.tsv","r");
  char hdr[256]; fgets(hdr,256,fc);
  Curve cv[16]; int nc=0;
  while(1){
    Curve c;
    if(fscanf(fc,"%d\t%d\t%d\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\n",&c.ci,&c.h,&c.bits,
      (unsigned long long*)&c.p,(unsigned long long*)&c.a,(unsigned long long*)&c.b,
      (unsigned long long*)&c.r,(unsigned long long*)&c.px,(unsigned long long*)&c.py)!=9) break;
    cv[nc++]=c;
  }
  fclose(fc);
  fprintf(stderr,"loaded %d curves\n", nc);
  int NT=100; int NJ=nc*NT;
  Row *rows=calloc(NJ,sizeof(Row));
  #pragma omp parallel for schedule(dynamic,1)
  for(int idx=0; idx<NJ; idx++){
    int ci=idx/NT, tr=idx%NT;
    const Curve *c=&cv[ci];
    uint64_t N=(uint64_t)c->h*c->r;
    Pt P={c->px,c->py,0};
    st=0x2402BEEF00000000ULL ^ ((uint64_t)ci<<24) ^ (uint64_t)tr;
    uint64_t x=1+rmod(N-1);
    Pt Q=ec_mul(x,P,c->p,c->a);
    uint64_t af=0, ap=0, wf=0, wp=0;
    g_tag = ci*1000 + tr*2;
    uint64_t xf=rho(P,Q,c->p,c->a,N, 0x2402F00000000000ULL ^ ((uint64_t)ci<<24) ^ (uint64_t)tr, &af, &wf);
    /* Pohlig-Hellman: clear cofactor h, solve order-r subgroup, then lift mod h */
    uint64_t a0=g_adds;
    Pt Pr=ec_mul(c->h,P,c->p,c->a), Qr=ec_mul(c->h,Q,c->p,c->a);
    g_tag = ci*1000 + tr*2 + 1;
    uint64_t d=rho(Pr,Qr,c->p,c->a,c->r, 0x2402A00000000000ULL ^ ((uint64_t)ci<<24) ^ (uint64_t)tr, &ap, &wp);
    /* lift: find t in [0,h) with [d + t*r]P == Q */
    uint64_t xp=0; int found=0;
    Pt cur=ec_mul(d,P,c->p,c->a);
    Pt rP=ec_mul(c->r,P,c->p,c->a);
    for(uint64_t t=0;t<(uint64_t)c->h;t++){
      if(!cur.inf && cur.x==Q.x && cur.y==Q.y){ xp=d+t*c->r; found=1; break; }
      if(t+1<(uint64_t)c->h) cur=ec_add(cur,rP,c->p,c->a);
    }
    if(!found){ fprintf(stderr,"PH LIFT FAIL ci=%d tr=%d\n",ci,tr); exit(1); }
    ap = g_adds - a0;
    if(xf!=x || xp!=x){ fprintf(stderr,"MISMATCH ci=%d tr=%d x=%llu xf=%llu xp=%llu\n",ci,tr,(unsigned long long)x,(unsigned long long)xf,(unsigned long long)xp); exit(1); }
    rows[idx]=(Row){ci,tr,x,xf,xp,af,ap,wf,wp};
  }
  FILE *fr=fopen("rows.tsv","w");
  fprintf(fr,"ci\ttr\tx\txf\txp\taf\tap\twf\twp\n");
  for(int i=0;i<NJ;i++) fprintf(fr,"%d\t%d\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\n",rows[i].ci,rows[i].tr,(unsigned long long)rows[i].x,(unsigned long long)rows[i].xf,(unsigned long long)rows[i].xp,(unsigned long long)rows[i].af,(unsigned long long)rows[i].ap,(unsigned long long)rows[i].wf,(unsigned long long)rows[i].wp);
  fclose(fr);
  return 0;
}
