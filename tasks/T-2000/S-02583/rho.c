/* T-1941 re-run: parallel rho with the negation map (A = 2) over m targets, Kuhn-Struik style.
   Everything here is written for this task; nothing from S-02372 is read or executed.

   Curve y^2 = x^3 + a*x + b over F_p, P of prime order r, targets Q_j = k_j * P, j = 0..m-1.
   Walker state (alpha, beta, t): W = alpha*P + beta*Q_t.  Jumps are multiples of P only, so a
   step changes alpha alone.  Class = {+-W}; the canonical representative takes y_c = min(y, p-y),
   which is what makes the walk an A = 2 class walk and what creates fruitless 2-cycles.

   Distinguished point: low DB bits of the canonical x are zero.  A DP is stored with its
   (alpha, beta, t).  A second DP on the same canonical x gives W1 = +-W2, i.e. for s in {+1,-1}
       alpha1 + beta1*k_{t1} = alpha2 + beta2*k_{t2}  (mod r),
   one linear relation in the unknowns k_0..k_{m-1}.  The canonical point is unique for a given x
   and both stored states are mapped to it before storage, so no sign choice is left open; the
   recovered scalars are still checked against the planted ones at the end.

   Escape from a detected short cycle, the contrast this task needs:
     emode 1  random        : replacement jump index drawn from the walker's rng
     emode 2  deterministic : replacement index is (i0 + 1) mod J, consuming no randomness

   Output, one line: kout[0..m-1] solved adds dps entries relations useless escapes restarts degen
*/
#include <stdio.h>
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
static inline u64 mmul(const Mont*m, u64 a, u64 b){
    u128 T = (u128)a*b; u64 mlo = (u64)T * m->ninv;
    u64 res = (u64)((T + (u128)mlo * m->n) >> 64);
    return res >= m->n ? res - m->n : res;
}
static inline u64 min_(const Mont*m, u64 a){ return mmul(m, a % m->n, m->r2); }
static inline u64 mout(const Mont*m, u64 a){ return mmul(m, a, 1); }
static inline u64 madd(const Mont*m, u64 a, u64 b){ u64 s=a+b; return s>=m->n||s<a ? s-m->n : s; }
static inline u64 msub(const Mont*m, u64 a, u64 b){ return a>=b ? a-b : a+m->n-b; }
static u64 mpow(const Mont*m, u64 a, u64 e){
    u64 r = m->one; while(e){ if(e&1) r = mmul(m,r,a); a = mmul(m,a,a); e >>= 1; } return r;
}
static inline u64 minv(const Mont*m, u64 a){ return mpow(m, a, m->n - 2); }

/* ---- field and curve ---- */
static Mont FP, FR;
static u64 CA;                 /* curve a, in Montgomery form */
typedef struct { u64 x, y; int inf; } Pt;

static Pt padd(Pt A, Pt B){
    Pt R; if(A.inf) return B; if(B.inf) return A;
    if(A.x == B.x){
        if(madd(&FP, A.y, B.y) == 0){ R.inf = 1; R.x = R.y = 0; return R; }
        u64 num = madd(&FP, madd(&FP, mmul(&FP, min_(&FP,3), mmul(&FP,A.x,A.x)), 0), CA);
        u64 l = mmul(&FP, num, minv(&FP, madd(&FP, A.y, A.y)));
        u64 x3 = msub(&FP, mmul(&FP,l,l), madd(&FP, A.x, A.x));
        R.x = x3; R.y = msub(&FP, mmul(&FP, l, msub(&FP, A.x, x3)), A.y); R.inf = 0; return R;
    }
    u64 l = mmul(&FP, msub(&FP,B.y,A.y), minv(&FP, msub(&FP,B.x,A.x)));
    u64 x3 = msub(&FP, msub(&FP, mmul(&FP,l,l), A.x), B.x);
    R.x = x3; R.y = msub(&FP, mmul(&FP, l, msub(&FP, A.x, x3)), A.y); R.inf = 0; return R;
}
static Pt pmul(u64 k, Pt A){
    Pt R; R.inf = 1; R.x = R.y = 0;
    while(k){ if(k&1) R = padd(R, A); A = padd(A, A); k >>= 1; }
    return R;
}

static u64 SM(u64 x){
    x += 0x9E3779B97F4A7C15ULL;
    u64 z = x;
    z = (z ^ (z>>30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z>>27)) * 0x94D049BB133111EBULL;
    return z ^ (z>>31);
}
static u64 RS;
static inline u64 rnd64(void){ RS ^= RS<<13; RS ^= RS>>7; RS ^= RS<<17; return RS; }

/* ---- DP table: open addressing on the canonical x ---- */
#define TBITS 22
#define TSIZE (1u<<TBITS)
static u64 tkey[TSIZE]; static int tused[TSIZE];
static u64 talpha[TSIZE], tbeta[TSIZE]; static int ttgt[TSIZE];

/* ---- relation matrix over Z_r, m unknowns + rhs, reduced as rows arrive ---- */
#define MAXM 16
static u64 piv[MAXM][MAXM+1]; static int pivcol[MAXM]; static int nrows;

static int add_relation(u64 *row, int m){
    /* row has m coefficients and a constant term at index m, all in Montgomery form mod r */
    u64 w[MAXM+1];
    for(int i=0;i<=m;i++) w[i] = row[i];
    for(int i=0;i<nrows;i++){
        u64 c = w[pivcol[i]];
        if(c){
            for(int j=0;j<=m;j++) w[j] = msub(&FR, w[j], mmul(&FR, c, piv[i][j]));
        }
    }
    int lead = -1;
    for(int j=0;j<m;j++) if(w[j]){ lead = j; break; }
    if(lead < 0) return 0;                    /* dependent, or inconsistent: ignore */
    u64 ic = minv(&FR, w[lead]);
    for(int j=0;j<=m;j++) w[j] = mmul(&FR, w[j], ic);
    for(int j=0;j<=m;j++) piv[nrows][j] = w[j];
    pivcol[nrows] = lead; nrows++;
    return 1;
}
static int solved_all(int m, u64 *out){
    if(nrows < m) return 0;
    /* back-substitute: rows are in echelon form with distinct pivot columns */
    for(int i=nrows-1;i>=0;i--){
        for(int k=i-1;k>=0;k--){
            u64 c = piv[k][pivcol[i]];
            if(c) for(int j=0;j<=m;j++) piv[k][j] = msub(&FR, piv[k][j], mmul(&FR, c, piv[i][j]));
        }
    }
    int seen[MAXM]; memset(seen,0,sizeof(seen));
    for(int i=0;i<nrows;i++) seen[pivcol[i]] = 1;
    for(int j=0;j<m;j++) if(!seen[j]) return 0;
    for(int i=0;i<nrows;i++) out[pivcol[i]] = mout(&FR, piv[i][m]);
    return 1;
}

int main(int argc, char **argv){
    int ai = 1;
    u64 p = strtoull(argv[ai++],0,10), ca = strtoull(argv[ai++],0,10), cb = strtoull(argv[ai++],0,10);
    u64 r = strtoull(argv[ai++],0,10);
    u64 px = strtoull(argv[ai++],0,10), py = strtoull(argv[ai++],0,10);
    int m = atoi(argv[ai++]);
    int J = atoi(argv[ai++]); int DB = atoi(argv[ai++]); int W = atoi(argv[ai++]);
    int emode = atoi(argv[ai++]); int escw = atoi(argv[ai++]);
    u64 capadds = strtoull(argv[ai++],0,10);   /* trail cap in additions, not in multiples of 2^DB,
                                                  so the sweep can step finer than a doubling */
    u64 seed = strtoull(argv[ai++],0,10), maxadds = strtoull(argv[ai++],0,10);
    u64 kseed = strtoull(argv[ai++],0,10);
    (void)cb;

    mont_init(&FP, p); mont_init(&FR, r);
    CA = min_(&FP, ca);
    RS = seed ? seed : 1;
    Pt P; P.x = min_(&FP, px); P.y = min_(&FP, py); P.inf = 0;

    /* targets: k_j planted from a published rule, Q_j = k_j P */
    u64 ktrue[MAXM]; Pt Q[MAXM];
    for(int j=0;j<m;j++){
        ktrue[j] = 1 + SM(kseed * 1000003ULL + (u64)j * 131071ULL) % (r-1);
        Q[j] = pmul(ktrue[j], P);
    }
    /* jump table: multiples of P only, so a step changes alpha alone */
    u64 *js = malloc(sizeof(u64)*J); Pt *jp = malloc(sizeof(Pt)*J);
    for(int i=0;i<J;i++){ js[i] = 1 + SM(seed*7919ULL + (u64)i*101ULL) % (r-1); jp[i] = pmul(js[i], P); }

    memset(tused,0,sizeof(tused)); nrows = 0;
    u64 mask = (DB >= 64) ? ~0ULL : ((1ULL<<DB)-1);
    u64 cap = capadds;

    /* walkers */
    u64 *al = malloc(sizeof(u64)*W), *be = malloc(sizeof(u64)*W);
    int *tg = malloc(sizeof(int)*W);
    Pt *wp = malloc(sizeof(Pt)*W);
    u64 *since = calloc(W, sizeof(u64));
    u64 hist[64][16]; u64 hn[64];
    if(W > 64){ fprintf(stderr,"W>64\n"); return 2; }

    u64 adds = 0, dps = 0, entries = 0, rels = 0, useless = 0, escapes = 0, restarts = 0, degen = 0;
    for(int i=0;i<W;i++){
        al[i] = 1 + rnd64() % (r-1); be[i] = 1 + rnd64() % (r-1); tg[i] = i % m;
        wp[i] = padd(pmul(al[i], P), pmul(be[i], Q[tg[i]]));
        hn[i] = 0; since[i] = 0;
    }
    u64 kout[MAXM]; int done = 0;

    while(!done && adds < maxadds){
        for(int i=0;i<W && !done;i++){
            if(wp[i].inf){ degen++; al[i] = 1 + rnd64()%(r-1); be[i] = 1 + rnd64()%(r-1);
                wp[i] = padd(pmul(al[i],P), pmul(be[i],Q[tg[i]])); hn[i]=0; since[i]=0; continue; }
            /* Fold onto the class representative BEFORE stepping: this is what makes the walk an
               A = 2 class walk, and it is what creates the fruitless 2-cycles the escape exists to
               break. Stepping from the raw point instead would be a plain rho with no folding. */
            u64 yo = mout(&FP, wp[i].y), xo = mout(&FP, wp[i].x);
            u64 yc = yo < p - yo ? yo : p - yo;
            if(yc != yo){
                wp[i].y = min_(&FP, yc);
                al[i] = al[i] ? r - al[i] : 0;
                be[i] = be[i] ? r - be[i] : 0;
            }
            u64 xc = xo;
            /* distinguished point */
            if((xc & mask) == 0){
                dps++;
                u64 a_ = min_(&FR, al[i]);
                u64 b_ = min_(&FR, be[i]);

                u64 h = SM(xc) & (TSIZE-1);
                int placed = 0;
                while(tused[h]){
                    if(tkey[h] == xc){
                        /* collision on the canonical representative: the canonical point is
                           unique for a given x, and both stored states were already mapped to it,
                           so there is no sign ambiguity and the relation is exact. */
                        {
                            u64 row[MAXM+1]; memset(row,0,sizeof(row));
                            u64 a2 = talpha[h], b2 = tbeta[h]; int t2 = ttgt[h];
                            row[tg[i]] = madd(&FR, row[tg[i]], b_);
                            row[t2]    = msub(&FR, row[t2], b2);
                            row[m]     = msub(&FR, a2, a_);
                            int any = 0; for(int j=0;j<m;j++) if(row[j]) any = 1;
                            if(!any){
                                /* the walker met its own stored point with the same (alpha, beta):
                                   it is inside a closed loop and can never produce a new relation,
                                   so it is restarted with fresh coefficients. */
                                useless++;
                                al[i] = 1 + rnd64()%(r-1); be[i] = 1 + rnd64()%(r-1);
                                wp[i] = padd(pmul(al[i],P), pmul(be[i],Q[tg[i]]));
                                hn[i]=0; since[i]=0; restarts++;
                            }
                            else rels += add_relation(row, m);
                        }
                        if(solved_all(m, kout)) done = 1;
                        placed = 1; break;
                    }
                    h = (h+1) & (TSIZE-1);
                }
                if(!placed){
                    tused[h]=1; tkey[h]=xc; talpha[h]=a_; tbeta[h]=b_; ttgt[h]=tg[i]; entries++;
                }
                since[i] = 0; hn[i] = 0;
                if(done) break;
            }
            /* short-cycle detection on the canonical x over lags 2..16 */
            int hit = 0;
            for(int L=2; L<=16 && L<=hn[i]; L++) if(hist[i][(hn[i]-L)&15] == xc){ hit = L; break; }
            hist[i][hn[i]&15] = xc; hn[i]++;

            u64 base = SM(xc ^ 0xA5A5A5A5A5A5A5A5ULL);
            int ix = (int)(base % (u64)J);
            if(hit && hit <= escw){
                escapes++;
                int shift;
                if(emode == 2) shift = 1;                       /* deterministic: index + 1 */
                else shift = 1 + (int)(rnd64() % (u64)(J-1));    /* random replacement */
                ix = (ix + shift) % J;
            }
            wp[i] = padd(wp[i], jp[ix]);
            al[i] = (al[i] + js[ix]) % r;
            adds++; since[i]++;
            if(since[i] > cap){
                restarts++;
                al[i] = 1 + rnd64()%(r-1); be[i] = 1 + rnd64()%(r-1);
                wp[i] = padd(pmul(al[i],P), pmul(be[i],Q[tg[i]]));
                hn[i]=0; since[i]=0;
            }
        }
    }
    int ok = done;
    if(done) for(int j=0;j<m;j++) if(kout[j] != ktrue[j]) ok = 0;
    for(int j=0;j<m;j++) printf("%llu\t", (unsigned long long)(done ? kout[j] : 0));
    printf("%d\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\n", ok,
        (unsigned long long)adds,(unsigned long long)dps,(unsigned long long)entries,
        (unsigned long long)rels,(unsigned long long)useless,(unsigned long long)escapes,
        (unsigned long long)restarts,(unsigned long long)degen);
    return 0;
}
