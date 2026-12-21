#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 u128;
static int g_L=16;
static inline uint64_t splitmix64(uint64_t *s){uint64_t z=(*s+=0x9e3779b97f4a7c15ULL);z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;z=(z^(z>>27))*0x94d049bb133111ebULL;return z^(z>>31);}
static inline uint64_t hash_x(uint64_t z){z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;z=(z^(z>>27))*0x94d049bb133111ebULL;return z^(z>>31);}
typedef struct{int bits;uint64_t c,mask,p,r,a,ip,lam,lam_m,r_ninv,r_r2,half_p;}Ctx;
static inline uint64_t pm_red(u128 t,const Ctx*mc){uint64_t s=((uint64_t)t&mc->mask)+(uint64_t)(t>>mc->bits)*mc->c;uint64_t s2=(s&mc->mask)+(s>>mc->bits)*mc->c;if(s2>=mc->p)s2-=mc->p;if(s2>=mc->p)s2-=mc->p;return s2;}
static inline uint64_t pm_mul(uint64_t a,uint64_t b,const Ctx*mc){return pm_red((u128)a*(u128)b,mc);}
static inline uint64_t pm_add(uint64_t a,uint64_t b,uint64_t p){uint64_t s=a+b;return s>=p?s-p:s;}
static inline uint64_t pm_sub(uint64_t a,uint64_t b,uint64_t p){return a>=b?a-b:a+p-b;}
static inline uint64_t pm_neg(uint64_t a,uint64_t p){return a==0?0:p-a;}
static inline uint64_t pm_inv(uint64_t a,const Ctx*mc){uint64_t res=1,b=a,e=mc->p-2;while(e){if(e&1)res=pm_mul(res,b,mc);b=pm_mul(b,b,mc);e>>=1;}return res;}
static uint64_t mod_pow64(uint64_t b,uint64_t e,uint64_t m){uint64_t r=1%m;b%=m;while(e){if(e&1)r=(uint64_t)((u128)r*b%m);b=(uint64_t)((u128)b*b%m);e>>=1;}return r;}
static inline uint64_t r_add(uint64_t a,uint64_t b,uint64_t r){uint64_t s=a+b;return s>=r?s-r:s;}
static inline uint64_t r_sub(uint64_t a,uint64_t b,uint64_t r){return a>=b?a-b:a+r-b;}
static inline uint64_t r_neg(uint64_t a,uint64_t r){return a==0?0:r-a;}
static inline uint64_t r_mul(uint64_t a,uint64_t b,uint64_t r){return (uint64_t)((u128)a*b%r);}
static inline uint64_t r_mont_mul(uint64_t a,uint64_t b,uint64_t r,uint64_t ninv){u128 t=(u128)a*b;uint64_t m=(uint64_t)t*ninv;uint64_t res=(uint64_t)((t+(u128)m*r)>>64);return res>=r?res-r:res;}
typedef struct{uint64_t x,y;int inf;}ECPt;
static ECPt ec_add_s(ECPt P,ECPt Q,const Ctx*mc){
    if (P.inf) return Q;
    if (Q.inf) return P;
    uint64_t p=mc->p,lm;
    if(P.x==Q.x){if(pm_add(P.y,Q.y,p)==0){ECPt O={0,0,1};return O;}uint64_t xx=pm_mul(P.x,P.x,mc);lm=pm_mul(pm_add(pm_add(pm_add(xx,xx,p),xx,p),mc->a,p),pm_inv(pm_add(P.y,P.y,p),mc),mc);}
    else lm=pm_mul(pm_sub(Q.y,P.y,p),pm_inv(pm_sub(Q.x,P.x,p),mc),mc);
    uint64_t x3=pm_sub(pm_sub(pm_mul(lm,lm,mc),P.x,p),Q.x,p);
    uint64_t y3=pm_sub(pm_mul(lm,pm_sub(P.x,x3,p),mc),P.y,p);
    ECPt R={x3,y3,0};return R;
}
static ECPt ec_mul_s(uint64_t k,ECPt P,const Ctx*mc){k%=mc->r;ECPt res={0,0,1},cur=P;while(k){if(k&1)res=ec_add_s(res,cur,mc);cur=ec_add_s(cur,cur,mc);k>>=1;}return res;}
/* Canonical G_4: choose x in {x, -x} minimal; then y in {y, -y} minimal.
 * If x -> -x, apply phi(x,y) = (-x, ip*y) => (a,b) -> (lam*a, lam*b).
 * If y -> -y, negate => (a,b) -> (-a, -b). */
static inline void canon_g4(uint64_t*x,uint64_t*y,uint64_t*a,uint64_t*b,const Ctx*mc){
    uint64_t x0=*x,x1=pm_neg(x0,mc->p),cx=x0,cy=*y;int e=0;
    if(x1<x0){cx=x1;cy=pm_mul(cy,mc->ip,mc);e=1;}
    int neg=0;if(cy>mc->half_p){cy=mc->p-cy;neg=1;}
    *x=cx;*y=cy;uint64_t r=mc->r;
    if(e){*a=r_mont_mul(*a,mc->lam_m,r,mc->r_ninv);*b=r_mont_mul(*b,mc->lam_m,r,mc->r_ninv);}
    if(neg){*a=r_neg(*a,r);*b=r_neg(*b,r);}
}
typedef struct{uint64_t key,a,b;}DPE;
typedef struct{DPE*tab;size_t mask,count,cap;}DPT;
static void dp_init(DPT*t){t->cap=64;t->mask=63;t->count=0;t->tab=calloc(64,sizeof(DPE));}
static void dp_grow(DPT*t){size_t nc=t->cap*2,nm=nc-1;DPE*nt=calloc(nc,sizeof(DPE));for(size_t i=0;i<t->cap;i++)if(t->tab[i].key){size_t pos=((t->tab[i].key*0x9e3779b97f4a7c15ULL)>>32)&nm;while(nt[pos].key)pos=(pos+1)&nm;nt[pos]=t->tab[i];}free(t->tab);t->tab=nt;t->cap=nc;t->mask=nm;}
static inline int dp_hit(DPT*t,uint64_t cx,uint64_t a,uint64_t b,uint64_t*oa,uint64_t*ob){if((t->count+1)*10>=t->cap*7)dp_grow(t);uint64_t k=cx+1;size_t pos=((k*0x9e3779b97f4a7c15ULL)>>32)&t->mask;while(t->tab[pos].key){if(t->tab[pos].key==k){*oa=t->tab[pos].a;*ob=t->tab[pos].b;return 1;}pos=(pos+1)&t->mask;}t->tab[pos]=(DPE){k,a,b};t->count++;return 0;}
#define W 64
#define MAX_J 512
static void run_one(int id,int ci,int ti,int jtab,int db,int em,uint64_t c,uint64_t p,uint64_t ca,uint64_t r,uint64_t px,uint64_t py,uint64_t ip,uint64_t lam,uint64_t sec,uint64_t sj,uint64_t sw){
    Ctx mc={44,c,(1ULL<<44)-1,p,r,ca,ip,lam,0,0,0,p>>1};
    uint64_t ri=1;for(int i=0;i<6;i++)ri*=2-r*ri;mc.r_ninv=(uint64_t)(0ULL-ri);
    uint64_t ro=(uint64_t)(((u128)1<<64)%r);mc.r_r2=(uint64_t)((u128)ro*ro%r);
    mc.lam_m=r_mont_mul(lam,mc.r_r2,r,mc.r_ninv);
    int jm=jtab-1;ECPt P={px,py,0},Q=ec_mul_s(sec,P,&mc);
    uint64_t jx[MAX_J],jy[MAX_J],ja[MAX_J],jb[MAX_J],rj=sj;
    for(int i=0;i<jtab;i++){uint64_t da=1+splitmix64(&rj)%(r-1),dbs=1+splitmix64(&rj)%(r-1);ECPt pt=ec_add_s(ec_mul_s(da,P,&mc),ec_mul_s(dbs,Q,&mc),&mc);while(pt.inf){da=1+splitmix64(&rj)%(r-1);pt=ec_add_s(ec_mul_s(da,P,&mc),ec_mul_s(dbs,Q,&mc),&mc);}jx[i]=pt.x;jy[i]=pt.y;ja[i]=da;jb[i]=dbs;}
    uint64_t wx[W],wy[W],wa[W],wb[W],hist[W][32],tlen[W],rw=sw;int li[W],hl[W],hp[W];
    for(int w=0;w<W;w++){uint64_t a0=1+splitmix64(&rw)%(r-1),b0=1+splitmix64(&rw)%(r-1);ECPt pt=ec_add_s(ec_mul_s(a0,P,&mc),ec_mul_s(b0,Q,&mc),&mc);while(pt.inf){a0=1+splitmix64(&rw)%(r-1);pt=ec_add_s(ec_mul_s(a0,P,&mc),ec_mul_s(b0,Q,&mc),&mc);}canon_g4(&pt.x,&pt.y,&a0,&b0,&mc);wx[w]=pt.x;wy[w]=pt.y;wa[w]=a0;wb[w]=b0;hl[w]=1;hp[w]=0;hist[w][0]=pt.x;tlen[w]=0;li[w]=0;}
    DPT dpt;dp_init(&dpt);uint64_t dpm=(1ULL<<db)-1,tcap=40ULL<<db,adds=0,esc=0,l2=0,caps=0,rk=0;int solved=0;
    uint64_t dx[W],pr[W],ia[W],spx[W],spy[W],sa[W],sb[W];int sl[W];
    while(!solved&&adds<100000000ULL){
        for(int w=0;w<W;w++){
            uint64_t rx=wx[w];int lim=hl[w]-1;if(lim>16)lim=16;int lag=0,h=hp[w];
            for(int l=2;l<=lim;l++)if(hist[w][(h-l)&31]==rx){lag=l;break;}
            int idx=(int)(hash_x(rx)&jm);
            if(lag){esc++;if(lag==2)l2++;
                if(em==0){idx=(li[w]+1)&jm;hl[w]=1;hp[w]=0;hist[w][0]=rx;}
                else if(em==2){idx=(li[w]+1+(int)(hash_x(esc)%jm))&jm;hl[w]=1;hp[w]=0;hist[w][0]=rx;}
                else if(em==6){int h0=idx;idx=(h0+1)&jm;for(int k=1;k<jtab;k++){int ci2=(h0+k)&jm;ECPt res=ec_add_s((ECPt){wx[w],wy[w],0},(ECPt){jx[ci2],jy[ci2],0},&mc);if(res.inf)continue;uint64_t x0=res.x,x1=pm_neg(x0,p),cx=x1<x0?x1:x0;int cl=0;int clm=(g_L<lim)?g_L:lim;for(int l=0;l<=clm;l++)if(hist[w][(h-l)&31]==cx){cl=1;break;}if(!cl||k==jm){idx=ci2;break;}}}
            }
            li[w]=idx;spx[w]=jx[idx];spy[w]=jy[idx];sa[w]=ja[idx];sb[w]=jb[idx];
            if(rx==spx[w]){sl[w]=1;dx[w]=1;}else{sl[w]=0;dx[w]=pm_sub(spx[w],rx,p);}
        }
        pr[0]=dx[0];for(int w=1;w<W;w++)pr[w]=pm_mul(pr[w-1],dx[w],&mc);uint64_t inv=pm_inv(pr[W-1],&mc);
        for(int w=W-1;w>=1;w--){ia[w]=pm_mul(inv,pr[w-1],&mc);inv=pm_mul(inv,dx[w],&mc);}ia[0]=inv;
        for(int w=0;w<W;w++){
            uint64_t nx,ny,na,nb;int rst=0;
            if(!sl[w]){uint64_t lm=pm_mul(pm_sub(spy[w],wy[w],p),ia[w],&mc);nx=pm_sub(pm_sub(pm_mul(lm,lm,&mc),wx[w],p),spx[w],p);ny=pm_sub(pm_mul(lm,pm_sub(wx[w],nx,p),&mc),wy[w],p);na=r_add(wa[w],sa[w],r);nb=r_add(wb[w],sb[w],r);}
            else{ECPt res=ec_add_s((ECPt){wx[w],wy[w],0},(ECPt){spx[w],spy[w],0},&mc);if(res.inf){rst=1;nx=ny=na=nb=0;}else{nx=res.x;ny=res.y;na=r_add(wa[w],sa[w],r);nb=r_add(wb[w],sb[w],r);}}
            adds++;tlen[w]++;
            if(!rst){canon_g4(&nx,&ny,&na,&nb,&mc);wx[w]=nx;wy[w]=ny;wa[w]=na;wb[w]=nb;int nh=(hp[w]+1)&31;hp[w]=nh;hist[w][nh]=nx;if(hl[w]<17)hl[w]++;
                if((nx&dpm)==0){uint64_t oa,ob;if(dp_hit(&dpt,nx,na,nb,&oa,&ob)){if(ob!=nb){rk=r_mul(r_sub(oa,na,r),mod_pow64(r_sub(nb,ob,r),r-2,r),r);solved=1;break;}else rst=1;}else tlen[w]=0;}
                else if(tlen[w]>=tcap){caps++;rst=1;}
            }
            if(rst){uint64_t a0=1+splitmix64(&rw)%(r-1),b0=1+splitmix64(&rw)%(r-1);ECPt pt=ec_add_s(ec_mul_s(a0,P,&mc),ec_mul_s(b0,Q,&mc),&mc);while(pt.inf){a0=1+splitmix64(&rw)%(r-1);pt=ec_add_s(ec_mul_s(a0,P,&mc),ec_mul_s(b0,Q,&mc),&mc);}canon_g4(&pt.x,&pt.y,&a0,&b0,&mc);wx[w]=pt.x;wy[w]=pt.y;wa[w]=a0;wb[w]=b0;hl[w]=1;hp[w]=0;hist[w][0]=pt.x;tlen[w]=0;li[w]=0;}
        }
    }
    free(dpt.tab);
    printf("%d %d %d %d %d %d %d %llu %llu %llu %llu %llu\n",id,ci,ti,jtab,db,em,solved,(unsigned long long)adds,(unsigned long long)rk,(unsigned long long)esc,(unsigned long long)l2,(unsigned long long)caps);
}
int main(int argc,char**argv){if(argc>=2)g_L=atoi(argv[1]);
    int id,ci,ti,jt,db,em;uint64_t c,p,a,r,px,py,ip,lam,sec,sj,sw;
    while(scanf("%d %d %d %d %d %d %llu %llu %llu %llu %llu %llu %llu %llu %llu %llx %llx",&id,&ci,&ti,&jt,&db,&em,(unsigned long long*)&c,(unsigned long long*)&p,(unsigned long long*)&a,(unsigned long long*)&r,(unsigned long long*)&px,(unsigned long long*)&py,(unsigned long long*)&ip,(unsigned long long*)&lam,(unsigned long long*)&sec,(unsigned long long*)&sj,(unsigned long long*)&sw)==17)
        run_one(id,ci,ti,jt,db,em,c,p,a,r,px,py,ip,lam,sec,sj,sw);
    return 0;
}
