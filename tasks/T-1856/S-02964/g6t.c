/* T-1718 negation / order-6 class walk on y^2 = x^3 + a*x + b over F_p, prime order r.
   A = 2: class = {+-P}, canonical representative y_c = min(y, p-y).
   A = 6: class = orbit under mu6 = {+-1, +-phi, +-phi^2}, phi(x,y) = (beta*x, y) = [lambda].
   Distinguished point: low DB bits of the canonical x are zero.
   Cycle detection: lags 2..16 on the canonical x, first match wins, window 16.
   Escape fires only when the matched lag <= escw (T-1618: escw = 4); longer repeats are
   counted but not escaped.  lagc[L] counts every step whose first match is at lag L;
   lage[L] counts only entries (previous step had no match), i.e. cycle-entry events.
   Escape (next jump replaced by a DIFFERENT one; the two modes differ only in where the
   replacement index comes from):
     emode 0  point-functional : i = splitmix(x_c ^ SALT) % (J-1), shifted past the original
     emode 1  random           : i = rng % (J-1), shifted past the original
     emode 2  deterministic     : i = (i0 + 1) mod J, consuming no randomness
     emode 3  used-plus-one      : i = (used + 1) mod J, where used is the index the ARRIVING step
                                   took. This is the semantics of engine1821: unlike emode 2 it can
                                   coincide with the natural index at the escape point, in which case
                                   the escape is a no-op and the cycle survives.
   Trail cap: capmult * 2^DB additions without a DP restarts the walker.
   Montgomery arithmetic for both moduli (p and r).
   Output TSV: solved k adds dps escapes capped restarts degen lag2..lag16
*/
#include <stdio.h>
#include <time.h>
#include <sys/time.h>
#include <sys/resource.h>
#include <stdlib.h>

static double now_wall(void){ struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9*t.tv_nsec; }
static double now_cpu(void){ struct rusage ru; getrusage(RUSAGE_SELF, &ru);
    return ru.ru_utime.tv_sec + 1e-6*ru.ru_utime.tv_usec + ru.ru_stime.tv_sec + 1e-6*ru.ru_stime.tv_usec; }
static double g_dptime = 0.0; static unsigned long long g_dpcalls = 0;
static double loadavg1(void){ double la[3]; if(getloadavg(la,3)==3) return la[0]; return -1.0; }
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

typedef uint64_t u64;
typedef unsigned __int128 u128;
typedef struct { u64 n, ninv, r2, one; } Mont;

static u64 inv64(u64 a){ u64 x=a; for(int i=0;i<6;i++) x *= 2 - a*x; return x; }
static void mont_init(Mont*m, u64 n){
    m->n = n; m->ninv = -inv64(n);
    m->one = (u64)(((u128)1<<64) % n);
    u64 t = m->one;
    for(int i=0;i<64;i++) t = (u64)(((u128)t<<1) % n);
    m->r2 = t;
}
static inline u64 mont_mul(const Mont*m, u64 a, u64 b){
    u128 T = (u128)a*b; u64 mlo = (u64)T * m->ninv;
    u64 res = (u64)((T + (u128)mlo * m->n) >> 64);
    return res >= m->n ? res - m->n : res;
}
static inline u64 mont_in(const Mont*m, u64 a){ return mont_mul(m, a % m->n, m->r2); }
static inline u64 mont_out(const Mont*m, u64 a){ return mont_mul(m, a, 1); }
static inline u64 addm(const Mont*m, u64 a, u64 b){ u64 s=a+b; if(s>=m->n||s<a) s-=m->n; return s; }
static inline u64 subm(const Mont*m, u64 a, u64 b){ return a>=b ? a-b : a + m->n - b; }
static u64 mont_pow(const Mont*m, u64 a, u64 e){
    u64 r = m->one, b = a;
    while(e){ if(e&1) r = mont_mul(m,r,b); b = mont_mul(m,b,b); e >>= 1; }
    return r;
}
static inline u64 mont_inv(const Mont*m, u64 a){ return mont_pow(m, a, m->n - 2); }

static Mont MP, MR;

/* ---------------- p-field layer, chosen at compile time ----------------
   default      : Montgomery representation (values held in Montgomery form)
   -DPMFIELD    : pseudo-Mersenne p = 2^PMk - PMc, values held in plain form.
   The walk itself is representation-independent: the jump index and the
   distinguished-point test both read the true canonical x, so both builds take the
   same indices, visit the same points and report the same addition count.  Only the
   seconds differ, which is the whole point of T-1856. */
static u64 PMk, PMc, PMp; static u128 PMmask;
/* PMK_CONST makes the fold shift a compile-time constant, which is the fair way to
   benchmark a pseudo-Mersenne reduction: a variable 128-bit shift costs more than the
   fold itself.  One binary per bit width. */
#ifdef PMK_CONST
#define PMSH PMK_CONST
#define PMMSK ((((u128)1) << PMK_CONST) - 1)
#else
#define PMSH PMk
#define PMMSK PMmask
#endif
/* Two folds suffice for a 96-bit product with k <= 48 and c < 2^20:
   after the first fold z < 2^k + 2^(96-k)*c < 2^64, after the second z < 2^k + 2^40 < 2p. */
static inline u64 pm_red(u128 z){
    /* first fold needs 128-bit width: (z >> k) < 2^48 and c < 2^20, so the product
       reaches 2^68.  The second fold has (t >> k) < 2^(64-k) <= 2^20, so c times it
       stays inside 64 bits and the whole tail is u64 work. */
    u128 t = (u128)(u64)(z & PMMSK) + (z >> PMSH) * (u128)PMc;
    u64 v = (u64)(t & PMMSK) + (u64)(t >> PMSH) * PMc;
    if(v >= PMp) v -= PMp;
    if(v >= PMp) v -= PMp;
    return v;
}
static inline u64 pm_mul(u64 a, u64 b){ return pm_red((u128)a * b); }
static inline u64 pm_add(u64 a, u64 b){ u64 s = a + b; return s >= PMp ? s - PMp : s; }
static inline u64 pm_sub(u64 a, u64 b){ return a >= b ? a - b : a + PMp - b; }
static u64 pm_pow(u64 a, u64 e){
    u64 r = 1, b = a;
    while(e){ if(e & 1) r = pm_mul(r, b); b = pm_mul(b, b); e >>= 1; }
    return r;
}
static inline u64 pm_inv(u64 a){ return pm_pow(a, PMp - 2); }

#ifdef PMFIELD
#define FMUL(a,b) pm_mul((a),(b))
#define FADD(a,b) pm_add((a),(b))
#define FSUB(a,b) pm_sub((a),(b))
#define FINV(a)   pm_inv((a))
#define FIN(a)    ((a) % PMp)
#define FOUT(a)   (a)
#define FONE      1ULL
#define FIELDNAME "pseudo-mersenne"
#else
#define FMUL(a,b) mont_mul(&MP,(a),(b))
#define FADD(a,b) addm(&MP,(a),(b))
#define FSUB(a,b) subm(&MP,(a),(b))
#define FINV(a)   mont_inv(&MP,(a))
#define FIN(a)    mont_in(&MP,(a))
#define FOUT(a)   mont_out(&MP,(a))
#define FONE      MP.one
#define FIELDNAME "montgomery"
#endif

static u64 Acurve, Beta, Beta2, Half, Rr;
static int Amode;
static u64 lamM, lam2M;

typedef struct { u64 x, y; int inf; } Pt;
static Pt pt_add(Pt A, Pt B){
    Pt R; R.inf=0; R.x=R.y=0;
    if(A.inf) return B;
    if(B.inf) return A;
    u64 lam;
    if(A.x==B.x){
        if(FADD(A.y, B.y)==0){ R.inf=1; return R; }
        u64 num = FADD(FMUL(FIN(3), FMUL(A.x, A.x)), Acurve);
        lam = FMUL(num, FINV(FADD(A.y, A.y)));
    } else {
        lam = FMUL(FSUB(B.y, A.y), FINV(FSUB(B.x, A.x)));
    }
    u64 x3 = FSUB(FSUB(FMUL(lam, lam), A.x), B.x);
    R.x = x3; R.y = FSUB(FMUL(lam, FSUB(A.x, x3)), A.y);
    return R;
}
static Pt pt_mul(u64 k, Pt A){
    Pt R; R.inf=1; R.x=R.y=0;
    while(k){ if(k&1) R = pt_add(R,A); A = pt_add(A,A); k >>= 1; }
    return R;
}
static inline u64 splitmix(u64 x){
    x += 0x9E3779B97F4A7C15ULL;
    x = (x ^ (x>>30)) * 0xBF58476D1CE4E5B9ULL;
    x = (x ^ (x>>27)) * 0x94D049BB133111EBULL;
    return x ^ (x>>31);
}
static u64 rngstate;
static inline u64 nextrand(void){ rngstate = rngstate*6364136223846793005ULL + 1442695040888963407ULL; return splitmix(rngstate); }

#define MAXJ 4096
#define JTAB 1024
#ifndef WALKERS
#define WALKERS 16
#endif
#define HIST 16
#define DPBITS 22
#define DPSIZE (1u<<DPBITS)
#define MGRP 16
static Pt jpt[MGRP][MAXJ]; static u64 jc[MGRP][MAXJ], jd[MGRP][MAXJ];
static int mtab = 1;
/* A second random stream, used only to build the jump tables, so that changing the number
   of independent tables does not shift the stream that draws walker starts and random
   escapes.  Walker starts are then identical across every value of mtab. */
static u64 jrngstate;
static inline u64 jrand(void){ jrngstate = jrngstate*6364136223846793005ULL + 1442695040888963407ULL; return splitmix(jrngstate); }
static u64 dp_key[DPSIZE], dp_a[DPSIZE], dp_b[DPSIZE];
static unsigned char dp_used[DPSIZE];
static u64 wx[WALKERS], wy[WALKERS], wa[WALKERS], wb[WALKERS];
static u64 hist[WALKERS][HIST]; static int hn[WALKERS];
static u64 since[WALKERS]; static int esc[WALKERS];
static u64 den[WALKERS], pre[WALKERS], invd[WALKERS];
static u64 lagc[HIST+1], lage[HIST+1];
static int lastidx[WALKERS];
static u64 noops; static u64 samei; static u64 escobs;
static int prevhit[WALKERS];

/* canonicalise (x,y) with exponents (ea,eb) in place */
static inline void canon(u64*x, u64*y, u64*ea, u64*eb){
    u64 xc = *x; int a3 = 0;
    if(Amode == 6){
        u64 x1 = FMUL(Beta, *x), x2 = FMUL(Beta2, *x);
        if(x1 < xc){ xc = x1; a3 = 1; }
        if(x2 < xc){ xc = x2; a3 = 2; }
    }
    u64 yc = *y; int s = 1;
    if(FOUT(*y) > Half){ yc = FSUB(0, *y); s = -1; }
    if(a3){ u64 L = (a3==1)?lamM:lam2M;
        *ea = mont_out(&MR, mont_mul(&MR, mont_in(&MR,*ea), L));
        *eb = mont_out(&MR, mont_mul(&MR, mont_in(&MR,*eb), L)); }
    if(s < 0){ *ea = (Rr - *ea) % Rr; *eb = (Rr - *eb) % Rr; }
    *x = xc; *y = yc;
}
static Pt Pbase, Qbase;
static u64 restarts_g;
static void reseed(int j){
    u64 a = nextrand() % Rr, b = nextrand() % Rr;
    Pt S = pt_add(pt_mul(a,Pbase), pt_mul(b,Qbase));
    u64 x = S.x, y = S.y, ea = a, eb = b;
    canon(&x,&y,&ea,&eb);
    wx[j]=x; wy[j]=y; wa[j]=ea; wb[j]=eb; hn[j]=0; since[j]=0; esc[j]=0; prevhit[j]=0;
    restarts_g++;
}

int main(int argc, char** argv){
    if(argc < 20){ fprintf(stderr,"usage: g6 A emode p a b beta r lam Px Py Qx Qy J DB capmult escw seed maxadds mtab [jseed]\n"); return 2; }
    int ai = 1;
    Amode = atoi(argv[ai++]); int emode = atoi(argv[ai++]);
    u64 p = strtoull(argv[ai++],0,10), ca = strtoull(argv[ai++],0,10), cb = strtoull(argv[ai++],0,10);
    u64 beta = strtoull(argv[ai++],0,10), r = strtoull(argv[ai++],0,10), lam = strtoull(argv[ai++],0,10);
    u64 px = strtoull(argv[ai++],0,10), py = strtoull(argv[ai++],0,10);
    u64 qx = strtoull(argv[ai++],0,10), qy = strtoull(argv[ai++],0,10);
    int J = atoi(argv[ai++]); int DB = atoi(argv[ai++]);
    u64 capmult = strtoull(argv[ai++],0,10);
    int escw = atoi(argv[ai++]);
    u64 seed = strtoull(argv[ai++],0,10), maxadds = strtoull(argv[ai++],0,10);
    mtab = atoi(argv[ai++]);
    if(mtab < 1) mtab = 1; if(mtab > MGRP) mtab = MGRP;
    /* jseed seeds the jump table only; walker starts keep coming from seed, so a table
       may be shared across instances while every instance still starts independently */
    u64 jseed = (argc > ai) ? strtoull(argv[ai++],0,10) : seed;
    double t_wall0 = now_wall(), t_cpu0 = now_cpu(), la0 = loadavg1();
    if(escw < 0) escw = 0; if(escw > HIST) escw = HIST;

    mont_init(&MP,p); mont_init(&MR,r);
    /* pseudo-Mersenne parameters, derived from p itself: p = 2^PMk - PMc */
    PMp = p; PMk = 64 - __builtin_clzll(p); PMc = (1ULL << PMk) - p;
    PMmask = ((u128)1 << PMk) - 1;
    if(PMc == 0 || PMc >= (1ULL<<20)){
#ifdef PMFIELD
        fprintf(stderr,"p = %llu is not pseudo-Mersenne with a small c (c = %llu)\n",
                (unsigned long long)p,(unsigned long long)PMc);
        return 2;
#endif
    }
    Rr = r; Acurve = FIN(ca); Half = (p-1)/2;
    Beta = beta ? FIN(beta) : FONE; Beta2 = FMUL(Beta, Beta);
    lamM = lam ? mont_in(&MR,lam) : MR.one; lam2M = mont_mul(&MR,lamM,lamM);
    rngstate = seed;
    jrngstate = jseed ^ 0x9E3779B97F4A7C15ULL;
    (void)cb;

    Pbase.x = FIN(px); Pbase.y = FIN(py); Pbase.inf = 0;
    Qbase.x = FIN(qx); Qbase.y = FIN(qy); Qbase.inf = 0;

    /* build the full JTAB table from the seed and use its first J entries, so that the
       random stream (and hence every reseed) is identical across J within an instance */
    for(int gq=0; gq<mtab; gq++){
        for(int i=0;i<JTAB;i++){
            u64 c = jrand() % r, d = jrand() % r;
            jc[gq][i]=c; jd[gq][i]=d;
            jpt[gq][i] = pt_add(pt_mul(c,Pbase), pt_mul(d,Qbase));
        }
    }
    /* optional 21st argument: dump the jump table and exit, so an independent
       reconstruction of ca[i], cb[i] mod r can be checked against this engine. */
    if(argc > ai && atoi(argv[ai]) == 1){
        for(int i=0;i<J;i++)
            printf("TAB\t%d\t%llu\t%llu\t%llu\t%llu\n", i,
                   (unsigned long long)jc[0][i], (unsigned long long)jd[0][i],
                   (unsigned long long)FOUT(jpt[0][i].x),
                   (unsigned long long)FOUT(jpt[0][i].y));
        return 0;
    }

    memset(dp_used,0,sizeof(dp_used));
    memset(lastidx,0,sizeof(lastidx)); noops = 0; samei = 0; escobs = 0;
    memset(lagc,0,sizeof(lagc));
    memset(lage,0,sizeof(lage));
    memset(prevhit,0,sizeof(prevhit));

    u64 cap = capmult << DB, dpmask = (1ULL<<DB)-1;
    u64 adds=0, dps=0, escapes=0, capped=0, degen=0, solved=0, kout=0, entries=0, useless=0;
    restarts_g = 0;
    for(int j=0;j<WALKERS;j++) reseed(j);

    while(adds < maxadds && !solved){
        int idx[WALKERS];
        for(int j=0;j<WALKERS;j++){
            u64 xo = FOUT(wx[j]);
            int i0 = (int)(splitmix(xo) % (u64)J);
            int i = i0;
            if(esc[j]){
                if(emode == 2){
                    i = (i0 + 1) % J;              /* deterministic escape: natural index plus one */
                } else if(emode == 3){
                    /* samei: the index the ARRIVING step used is the escape point's own
                       natural index, so used+1 and natural+1 are the same escape. */
                    escobs++; if(lastidx[j] == i0) samei++;
                    i = (lastidx[j] + 1) % J;      /* used index plus one: may equal i0 */
                    if(i == i0) noops++;
                } else {
                    u64 h = (emode==0) ? splitmix(xo ^ 0xA5A5A5A5A5A5A5A5ULL) : nextrand();
                    int d2 = (int)(h % (u64)(J-1));
                    i = (d2 >= i0) ? d2 + 1 : d2;  /* uniform over the J-1 other indices */
                }
                esc[j] = 0; escapes++;
            }
            idx[j] = i;
            den[j] = FSUB(jpt[j % mtab][i].x, wx[j]);
            if(den[j]==0) den[j] = FONE;
        }
        pre[0]=den[0];
        for(int j=1;j<WALKERS;j++) pre[j]=FMUL(pre[j-1], den[j]);
        u64 acc = FINV(pre[WALKERS-1]);
        for(int j=WALKERS-1;j>0;j--){ invd[j]=FMUL(acc, pre[j-1]); acc=FMUL(acc, den[j]); }
        invd[0]=acc;

        for(int j=0;j<WALKERS;j++){
            int i=idx[j]; int gq=j % mtab;
            if(wx[j]==jpt[gq][i].x){ degen++; reseed(j); continue; }
            u64 x1=wx[j], y1=wy[j], x2=jpt[gq][i].x, y2=jpt[gq][i].y;
            u64 lamv = FMUL(FSUB(y2, y1), invd[j]);
            u64 nx = FSUB(FSUB(FMUL(lamv, lamv), x1), x2);
            u64 ny = FSUB(FMUL(lamv, FSUB(x1, nx)), y1);
            adds++;
            u64 ea = wa[j] + jc[gq][i]; if(ea>=r) ea-=r;
            u64 eb = wb[j] + jd[gq][i]; if(eb>=r) eb-=r;
            canon(&nx,&ny,&ea,&eb);
            wx[j]=nx; wy[j]=ny; wa[j]=ea; wb[j]=eb; since[j]++; lastidx[j]=i;

            int hit=0;
            for(int L=2; L<=HIST; L++){
                if(hn[j] >= L && hist[j][(hn[j]-L) % HIST] == nx){ hit=L; break; }
            }
            hist[j][hn[j] % HIST] = nx; hn[j]++;
            if(hit){
                lagc[hit]++;
                if(!prevhit[j]) lage[hit]++;
                if(hit <= escw) esc[j] = 1;
            }
            prevhit[j] = hit ? 1 : 0;

            u64 xo2 = FOUT(nx);
            if((xo2 & dpmask)==0){
                double dp_t0 = now_wall(); g_dpcalls++;
                dps++;
                u64 slot = splitmix(xo2 ^ 0x1234567ULL) & (DPSIZE-1), probes=0;
                while(dp_used[slot] && dp_key[slot]!=xo2){
                    slot = (slot+1)&(DPSIZE-1);
                    if(++probes > (DPSIZE>>1)){ fprintf(stderr,"dp table full\n"); return 3; }
                }
                if(dp_used[slot]){
                    if(dp_b[slot]==eb) useless++;
                    else {
                        u64 dbb = (dp_b[slot] + r - eb) % r;
                        u64 daa = (ea + r - dp_a[slot]) % r;
                        kout = mont_out(&MR, mont_mul(&MR, mont_in(&MR,daa), mont_inv(&MR, mont_in(&MR,dbb))));
                        solved=1; g_dptime += now_wall() - dp_t0; g_dpcalls++; break;
                    }
                } else { dp_used[slot]=1; dp_key[slot]=xo2; dp_a[slot]=ea; dp_b[slot]=eb; entries++; }
                since[j]=0;
                g_dptime += now_wall() - dp_t0;
            }
            if(since[j] > cap){ capped++; reseed(j); }
        }
    }
    double t_wall = now_wall() - t_wall0, t_cpu = now_cpu() - t_cpu0, la1 = loadavg1();
    double cal0 = now_wall(); volatile double sink = 0;
    for(int i=0;i<200000;i++){ double a = now_wall(); double bb = now_wall(); sink += bb - a; }
    double timer_cost = (now_wall() - cal0) / 200000.0;   /* one pair of calls */
    double dp_raw = g_dptime;
    double dp_corr = g_dptime - (double)g_dpcalls * timer_cost;
    if(dp_corr < 0) dp_corr = 0;
    printf("%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu",
        (unsigned long long)solved,(unsigned long long)kout,(unsigned long long)adds,
        (unsigned long long)dps,(unsigned long long)entries,(unsigned long long)useless,
        (unsigned long long)escapes,(unsigned long long)capped,
        (unsigned long long)restarts_g,(unsigned long long)degen);
    for(int L=2;L<=HIST;L++) printf("\t%llu",(unsigned long long)lagc[L]);
    for(int L=2;L<=HIST;L++) printf("\t%llu",(unsigned long long)lage[L]);
    printf("\t%llu\t%llu\t%llu",(unsigned long long)noops,
           (unsigned long long)samei,(unsigned long long)escobs);
    printf("\t%s\t%.6f\t%.6f\t%.6f\t%.2f\t%.2f\t%llu\t%.6f\t%.6f\t%.9f\t%llu",
           FIELDNAME, t_wall, t_wall - dp_raw + dp_corr, t_cpu, la0, la1,
           (unsigned long long)(entries*32ULL), dp_raw, dp_corr, timer_cost,
           (unsigned long long)g_dpcalls);
    printf("\n");
    return 0;
}
