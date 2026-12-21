/*
 * Independent 44-bit distinguished-point Pollard-rho engine for T-3298.
 * Groups: G2 and G6 on j=0 curves, G4 on j=1728 curves.
 * Escape mode: confluent history-avoiding jump, lookback L.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>

typedef unsigned __int128 u128;

typedef struct {
    int bits;
    uint64_t c, mask, p, r, a, b, beta, beta2, ip, lam, lam2;
    uint64_t half_p;
    int gord;
} Ctx;

typedef struct { uint64_t x, y; int inf; } Pt;

static inline uint64_t splitmix64(uint64_t *state) {
    uint64_t z = (*state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static inline uint64_t hash_x(uint64_t z) {
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static inline uint64_t pm_red(u128 t, const Ctx *mc) {
    uint64_t s = ((uint64_t)t & mc->mask) + (uint64_t)(t >> mc->bits) * mc->c;
    uint64_t s2 = (s & mc->mask) + (s >> mc->bits) * mc->c;
    if (s2 >= mc->p) s2 -= mc->p;
    if (s2 >= mc->p) s2 -= mc->p;
    return s2;
}
static inline uint64_t pm_mul(uint64_t a, uint64_t b, const Ctx *mc) { return pm_red((u128)a * b, mc); }
static inline uint64_t pm_add(uint64_t a, uint64_t b, uint64_t p) { uint64_t s = a + b; return s >= p ? s - p : s; }
static inline uint64_t pm_sub(uint64_t a, uint64_t b, uint64_t p) { return a >= b ? a - b : a + p - b; }
static inline uint64_t pm_neg(uint64_t a, uint64_t p) { return a == 0 ? 0 : p - a; }

static uint64_t mod_pow(uint64_t base, uint64_t exp, uint64_t mod) {
    uint64_t res = 1 % mod;
    base %= mod;
    while (exp) {
        if (exp & 1) res = (uint64_t)(((u128)res * base) % mod);
        base = (uint64_t)(((u128)base * base) % mod);
        exp >>= 1;
    }
    return res;
}
static inline uint64_t pm_inv(uint64_t a, const Ctx *mc) { return mod_pow(a, mc->p - 2, mc->p); }
static inline uint64_t r_add(uint64_t a, uint64_t b, uint64_t r) { uint64_t s = a + b; return s >= r ? s - r : s; }
static inline uint64_t r_sub(uint64_t a, uint64_t b, uint64_t r) { return a >= b ? a - b : a + r - b; }
static inline uint64_t r_neg(uint64_t a, uint64_t r) { return a == 0 ? 0 : r - a; }
static inline uint64_t r_mul(uint64_t a, uint64_t b, uint64_t r) { return (uint64_t)(((u128)a * b) % r); }

static Pt ec_add(Pt P, Pt Q, const Ctx *mc) {
    if (P.inf) return Q;
    if (Q.inf) return P;
    uint64_t p = mc->p, lam;
    if (P.x == Q.x) {
        if (pm_add(P.y, Q.y, p) == 0) { Pt O = {0, 0, 1}; return O; }
        uint64_t xx = pm_mul(P.x, P.x, mc);
        uint64_t num = pm_add(pm_add(pm_add(xx, xx, p), xx, p), mc->a, p);
        lam = pm_mul(num, pm_inv(pm_add(P.y, P.y, p), mc), mc);
    } else {
        lam = pm_mul(pm_sub(Q.y, P.y, p), pm_inv(pm_sub(Q.x, P.x, p), mc), mc);
    }
    uint64_t x3 = pm_sub(pm_sub(pm_mul(lam, lam, mc), P.x, p), Q.x, p);
    uint64_t y3 = pm_sub(pm_mul(lam, pm_sub(P.x, x3, p), mc), P.y, p);
    Pt R = {x3, y3, 0};
    return R;
}

static Pt ec_mul(uint64_t k, Pt P, const Ctx *mc) {
    k %= mc->r;
    Pt res = {0, 0, 1}, cur = P;
    while (k) {
        if (k & 1) res = ec_add(res, cur, mc);
        cur = ec_add(cur, cur, mc);
        k >>= 1;
    }
    return res;
}

static uint64_t canon_x(uint64_t x, const Ctx *mc) {
    if (mc->gord == 6) {
        uint64_t x1 = pm_mul(x, mc->beta, mc);
        uint64_t x2 = pm_mul(x, mc->beta2, mc);
        uint64_t m = x;
        if (x1 < m) m = x1;
        if (x2 < m) m = x2;
        return m;
    }
    if (mc->gord == 4) {
        uint64_t xn = pm_neg(x, mc->p);
        return xn < x ? xn : x;
    }
    return x;
}

static void canon(uint64_t *x, uint64_t *y, uint64_t *a, uint64_t *b, const Ctx *mc) {
    uint64_t cx = *x;
    int e = 0;
    if (mc->gord == 6) {
        uint64_t x0 = *x;
        uint64_t x1 = pm_mul(x0, mc->beta, mc);
        uint64_t x2 = pm_mul(x0, mc->beta2, mc);
        if (x0 <= x1 && x0 <= x2) { cx = x0; e = 0; }
        else if (x1 <= x2) { cx = x1; e = 1; }
        else { cx = x2; e = 2; }
    } else if (mc->gord == 4) {
        uint64_t x0 = *x, x1 = pm_neg(x0, mc->p);
        if (x1 < x0) {
            cx = x1;
            *y = pm_mul(*y, mc->ip, mc);
            e = 1;
        }
    }
    uint64_t cy = *y;
    int neg = 0;
    if (cy > mc->half_p) { cy = mc->p - cy; neg = 1; }
    *x = cx; *y = cy;
    uint64_t r = mc->r;
    if (e == 0) {
        if (neg) { *a = r_neg(*a, r); *b = r_neg(*b, r); }
    } else if (mc->gord == 6) {
        uint64_t lm = (e == 1) ? mc->lam : mc->lam2;
        uint64_t na = r_mul(*a, lm, r);
        uint64_t nb = r_mul(*b, lm, r);
        if (neg) { na = r_neg(na, r); nb = r_neg(nb, r); }
        *a = na; *b = nb;
    } else {
        uint64_t na = r_mul(*a, mc->lam, r);
        uint64_t nb = r_mul(*b, mc->lam, r);
        if (neg) { na = r_neg(na, r); nb = r_neg(nb, r); }
        *a = na; *b = nb;
    }
}

typedef struct { uint64_t key, a, b; } DPE;
typedef struct { DPE *tab; size_t mask, count, cap; } DPT;

static void dp_init(DPT *t) {
    t->cap = 64; t->mask = 63; t->count = 0;
    t->tab = (DPE *)calloc(t->cap, sizeof(DPE));
}
static void dp_grow(DPT *t) {
    size_t nc = t->cap * 2, nm = nc - 1;
    DPE *nt = (DPE *)calloc(nc, sizeof(DPE));
    for (size_t i = 0; i < t->cap; i++) if (t->tab[i].key) {
        size_t pos = ((t->tab[i].key * 0x9e3779b97f4a7c15ULL) >> 32) & nm;
        while (nt[pos].key) pos = (pos + 1) & nm;
        nt[pos] = t->tab[i];
    }
    free(t->tab); t->tab = nt; t->cap = nc; t->mask = nm;
}
static int dp_hit(DPT *t, uint64_t cx, uint64_t a, uint64_t b, uint64_t *oa, uint64_t *ob) {
    if ((t->count + 1) * 10 >= t->cap * 7) dp_grow(t);
    uint64_t k = cx + 1;
    size_t pos = ((k * 0x9e3779b97f4a7c15ULL) >> 32) & t->mask;
    while (t->tab[pos].key) {
        if (t->tab[pos].key == k) { *oa = t->tab[pos].a; *ob = t->tab[pos].b; return 1; }
        pos = (pos + 1) & t->mask;
    }
    t->tab[pos].key = k; t->tab[pos].a = a; t->tab[pos].b = b; t->count++;
    return 0;
}

#define WALKERS 64
#define HIST 32
#define HMASK 31

typedef struct {
    int gord, ci, ti, jtab, L;
    uint64_t c, p, a, b, r, px, py, beta, ip, lam, sec, sj, sw;
    int solved;
    uint64_t adds, rk, esc, lag2, caps;
} Job;

static Job *jobs;
static int njobs, next_job;
static pthread_mutex_t mtx = PTHREAD_MUTEX_INITIALIZER;

static void run_job(Job *jb) {
    Ctx mc;
    memset(&mc, 0, sizeof(mc));
    mc.bits = 44;
    mc.c = jb->c;
    mc.mask = (1ULL << 44) - 1;
    mc.p = jb->p;
    mc.r = jb->r;
    mc.a = jb->a;
    mc.b = jb->b;
    mc.beta = jb->beta;
    mc.beta2 = jb->beta ? pm_mul(jb->beta, jb->beta, &mc) : 0;
    mc.ip = jb->ip;
    mc.lam = jb->lam;
    mc.lam2 = r_mul(jb->lam, jb->lam, jb->r);
    mc.half_p = jb->p >> 1;
    mc.gord = jb->gord;

    Pt P = {jb->px, jb->py, 0};
    Pt Q = ec_mul(jb->sec, P, &mc);
    int J = jb->jtab;
    int jmask = J - 1;
    int L = jb->L;

    uint64_t jx[64], jy[64], ja[64], jbco[64];
    uint64_t rngj = jb->sj;
    for (int i = 0; i < J; i++) {
        uint64_t da = 1 + splitmix64(&rngj) % (mc.r - 1);
        uint64_t db = 1 + splitmix64(&rngj) % (mc.r - 1);
        Pt pt = ec_add(ec_mul(da, P, &mc), ec_mul(db, Q, &mc), &mc);
        while (pt.inf) {
            da = 1 + splitmix64(&rngj) % (mc.r - 1);
            pt = ec_add(ec_mul(da, P, &mc), ec_mul(db, Q, &mc), &mc);
        }
        jx[i] = pt.x; jy[i] = pt.y; ja[i] = da; jbco[i] = db;
    }

    uint64_t rngw = jb->sw;
    uint64_t wx[WALKERS], wy[WALKERS], wa[WALKERS], wb[WALKERS];
    uint64_t hist[WALKERS][HIST];
    int hlen[WALKERS], hpos[WALKERS];
    uint64_t tlen[WALKERS];
    for (int w = 0; w < WALKERS; w++) {
        uint64_t a0 = 1 + splitmix64(&rngw) % (mc.r - 1);
        uint64_t b0 = 1 + splitmix64(&rngw) % (mc.r - 1);
        Pt pt = ec_add(ec_mul(a0, P, &mc), ec_mul(b0, Q, &mc), &mc);
        while (pt.inf) {
            a0 = 1 + splitmix64(&rngw) % (mc.r - 1);
            pt = ec_add(ec_mul(a0, P, &mc), ec_mul(b0, Q, &mc), &mc);
        }
        canon(&pt.x, &pt.y, &a0, &b0, &mc);
        wx[w] = pt.x; wy[w] = pt.y; wa[w] = a0; wb[w] = b0;
        hlen[w] = 1; hpos[w] = 0; hist[w][0] = pt.x; tlen[w] = 0;
    }

    DPT dpt; dp_init(&dpt);
    uint64_t dpm = (1ULL << 12) - 1;
    uint64_t trail_cap = 40ULL << 12;
    uint64_t adds = 0, esc = 0, lag2 = 0, caps = 0, rk = 0;
    int solved = 0;
    uint64_t dx[WALKERS], prod[WALKERS], inva[WALKERS];
    uint64_t spx[WALKERS], spy[WALKERS], sa[WALKERS], sb[WALKERS];
    int slow[WALKERS];

    while (!solved && adds < 100000000ULL) {
        for (int w = 0; w < WALKERS; w++) {
            uint64_t rx = wx[w];
            int lim = hlen[w] - 1;
            if (lim > 16) lim = 16;
            int lag = 0;
            int hp = hpos[w];
            for (int l = 2; l <= lim; l++) {
                if (hist[w][(hp - l) & HMASK] == rx) { lag = l; break; }
            }
            int idx = (int)(hash_x(rx) & (uint64_t)jmask);
            if (lag) {
                esc++;
                if (lag == 2) lag2++;
                int h0 = idx;
                idx = (h0 + 1) & jmask;
                for (int k = 1; k < J; k++) {
                    int ci = (h0 + k) & jmask;
                    Pt res = ec_add((Pt){wx[w], wy[w], 0}, (Pt){jx[ci], jy[ci], 0}, &mc);
                    if (res.inf) continue;
                    uint64_t cx = canon_x(res.x, &mc);
                    int clash = 0;
                    int clim = L < lim ? L : lim;
                    for (int l = 0; l <= clim; l++) {
                        if (hist[w][(hp - l) & HMASK] == cx) { clash = 1; break; }
                    }
                    if (!clash || k == J - 1) { idx = ci; break; }
                }
            }
            spx[w] = jx[idx]; spy[w] = jy[idx]; sa[w] = ja[idx]; sb[w] = jbco[idx];
            if (rx == spx[w]) { slow[w] = 1; dx[w] = 1; }
            else { slow[w] = 0; dx[w] = pm_sub(spx[w], rx, mc.p); }
        }
        prod[0] = dx[0];
        for (int w = 1; w < WALKERS; w++) prod[w] = pm_mul(prod[w - 1], dx[w], &mc);
        uint64_t inv = pm_inv(prod[WALKERS - 1], &mc);
        for (int w = WALKERS - 1; w >= 1; w--) {
            inva[w] = pm_mul(inv, prod[w - 1], &mc);
            inv = pm_mul(inv, dx[w], &mc);
        }
        inva[0] = inv;

        for (int w = 0; w < WALKERS; w++) {
            uint64_t nx, ny, na, nb;
            int restart = 0;
            if (!slow[w]) {
                uint64_t lm = pm_mul(pm_sub(spy[w], wy[w], mc.p), inva[w], &mc);
                nx = pm_sub(pm_sub(pm_mul(lm, lm, &mc), wx[w], mc.p), spx[w], mc.p);
                ny = pm_sub(pm_mul(lm, pm_sub(wx[w], nx, mc.p), &mc), wy[w], mc.p);
                na = r_add(wa[w], sa[w], mc.r);
                nb = r_add(wb[w], sb[w], mc.r);
            } else {
                Pt res = ec_add((Pt){wx[w], wy[w], 0}, (Pt){spx[w], spy[w], 0}, &mc);
                if (res.inf) { restart = 1; nx = ny = na = nb = 0; }
                else {
                    nx = res.x; ny = res.y;
                    na = r_add(wa[w], sa[w], mc.r);
                    nb = r_add(wb[w], sb[w], mc.r);
                }
            }
            adds++;
            tlen[w]++;
            if (!restart) {
                canon(&nx, &ny, &na, &nb, &mc);
                wx[w] = nx; wy[w] = ny; wa[w] = na; wb[w] = nb;
                int nh = (hpos[w] + 1) & HMASK;
                hpos[w] = nh; hist[w][nh] = nx;
                if (hlen[w] < 17) hlen[w]++;
                if ((nx & dpm) == 0) {
                    uint64_t oa, ob;
                    if (dp_hit(&dpt, nx, na, nb, &oa, &ob)) {
                        if (ob != nb) {
                            uint64_t num = r_sub(oa, na, mc.r);
                            uint64_t den = r_sub(nb, ob, mc.r);
                            rk = r_mul(num, mod_pow(den, mc.r - 2, mc.r), mc.r);
                            solved = 1;
                            break;
                        } else restart = 1;
                    } else tlen[w] = 0;
                } else if (tlen[w] >= trail_cap) {
                    caps++;
                    restart = 1;
                }
            }
            if (restart) {
                uint64_t a0 = 1 + splitmix64(&rngw) % (mc.r - 1);
                uint64_t b0 = 1 + splitmix64(&rngw) % (mc.r - 1);
                Pt pt = ec_add(ec_mul(a0, P, &mc), ec_mul(b0, Q, &mc), &mc);
                while (pt.inf) {
                    a0 = 1 + splitmix64(&rngw) % (mc.r - 1);
                    pt = ec_add(ec_mul(a0, P, &mc), ec_mul(b0, Q, &mc), &mc);
                }
                canon(&pt.x, &pt.y, &a0, &b0, &mc);
                wx[w] = pt.x; wy[w] = pt.y; wa[w] = a0; wb[w] = b0;
                hlen[w] = 1; hpos[w] = 0; hist[w][0] = pt.x; tlen[w] = 0;
            }
        }
    }
    free(dpt.tab);
    jb->solved = solved;
    jb->adds = adds;
    jb->rk = rk;
    jb->esc = esc;
    jb->lag2 = lag2;
    jb->caps = caps;
}

static void *worker(void *arg) {
    (void)arg;
    for (;;) {
        int i;
        pthread_mutex_lock(&mtx);
        i = next_job++;
        pthread_mutex_unlock(&mtx);
        if (i >= njobs) break;
        run_job(&jobs[i]);
    }
    return NULL;
}

int main(int argc, char **argv) {
    int nthreads = argc >= 2 ? atoi(argv[1]) : 4;
    if (nthreads < 1) nthreads = 1;
    int cap = 8192;
    jobs = (Job *)calloc((size_t)cap, sizeof(Job));
    njobs = 0;
    char line[768];
    while (fgets(line, sizeof(line), stdin)) {
        if (line[0] == '\n' || line[0] == '#') continue;
        Job *jb = &jobs[njobs++];
        memset(jb, 0, sizeof(*jb));
        int n = sscanf(line,
            "%d %d %d %d %d %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu %llx %llx",
            &jb->gord, &jb->ci, &jb->ti, &jb->jtab, &jb->L,
            (unsigned long long *)&jb->c, (unsigned long long *)&jb->p,
            (unsigned long long *)&jb->a, (unsigned long long *)&jb->b,
            (unsigned long long *)&jb->r,
            (unsigned long long *)&jb->px, (unsigned long long *)&jb->py,
            (unsigned long long *)&jb->beta, (unsigned long long *)&jb->ip,
            (unsigned long long *)&jb->lam, (unsigned long long *)&jb->sec,
            (unsigned long long *)&jb->sj, (unsigned long long *)&jb->sw);
        if (n != 18) { fprintf(stderr, "bad line: %s\n", line); return 1; }
    }
    next_job = 0;
    pthread_t *th = (pthread_t *)malloc((size_t)nthreads * sizeof(pthread_t));
    for (int t = 0; t < nthreads; t++) pthread_create(&th[t], NULL, worker, NULL);
    for (int t = 0; t < nthreads; t++) pthread_join(th[t], NULL);
    free(th);
    for (int i = 0; i < njobs; i++) {
        Job *jb = &jobs[i];
        printf("%d %d %d %d %d %d %llu %llu %llu %llu %llu\n",
               jb->gord, jb->ci, jb->ti, jb->jtab, jb->L, jb->solved,
               (unsigned long long)jb->adds, (unsigned long long)jb->rk,
               (unsigned long long)jb->esc, (unsigned long long)jb->lag2,
               (unsigned long long)jb->caps);
    }
    free(jobs);
    return 0;
}
