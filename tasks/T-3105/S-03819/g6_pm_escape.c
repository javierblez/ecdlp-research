#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/*
 * Clean-room, no-peer-code single-core P-core-pinned pseudo-Mersenne G6 class-walk
 * benchmark for T-1856 (D-05):
 *   - j=0 curves y^2 = x^3 + b over p = 2^k - c (k in {44, 48}, c < 2^13, p = 1 mod 3)
 *   - W=64 lockstep walkers with 64-wide batch inversion
 *   - Exact G6 canonical orbit representative on raw coordinates (no Montgomery bug)
 *   - J=256 jump table, lags 2..16 cycle check, deterministic (h(rx)+1)&255 (no hist reset)
 *     or random escape, trail cap = 40 * 2^DB
 *   - Timer starts strictly AFTER all curve/table/walker/DPT setup (zero startup intercept)
 *   - Dynamic per-job DP hash table (starts at 64 entries = 1,536 B, doubles at 70% load)
 *   - Separate zero-stopwatch-overhead DP-insertion replay timer via CLOCK_MONOTONIC
 */

typedef unsigned __int128 u128;

static inline uint64_t mono_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static inline uint64_t cpu_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static inline uint64_t splitmix64(uint64_t *state) {
    uint64_t z = (*state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static inline uint64_t hash_x(uint64_t rx) {
    uint64_t z = rx;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

typedef struct {
    int bits;
    uint64_t c;
    uint64_t mask;
    uint64_t p;
    uint64_t r;
    uint64_t b;
    uint64_t beta;
    uint64_t beta2;
    uint64_t lam;
    uint64_t lam2;
    uint64_t lam_m;   /* lam * 2^64 mod r */
    uint64_t lam2_m;  /* lam^2 * 2^64 mod r */
    uint64_t neg1_m;  /* (r-1) * 2^64 mod r */
    uint64_t r_ninv;  /* -r^{-1} mod 2^64 */
    uint64_t r_r2;    /* 2^128 mod r */
    uint64_t half_p;
} PMCtx;

static inline uint64_t pm_red(u128 t, const PMCtx *mc) {
    uint64_t lo = (uint64_t)t & mc->mask;
    uint64_t hi = (uint64_t)(t >> mc->bits);
    uint64_t s = lo + hi * mc->c;
    uint64_t s2 = (s & mc->mask) + (s >> mc->bits) * mc->c;
    if (s2 >= mc->p) s2 -= mc->p;
    if (s2 >= mc->p) s2 -= mc->p;
    return s2;
}

static inline uint64_t pm_mul(uint64_t a, uint64_t b, const PMCtx *mc) {
    return pm_red((u128)a * (u128)b, mc);
}

static inline uint64_t pm_add(uint64_t a, uint64_t b, uint64_t p) {
    uint64_t s = a + b;
    return (s >= p) ? (s - p) : s;
}

static inline uint64_t pm_sub(uint64_t a, uint64_t b, uint64_t p) {
    return (a >= b) ? (a - b) : (a + p - b);
}

static uint64_t mod_pow64(uint64_t base, uint64_t exp, uint64_t mod) {
    uint64_t res = 1 % mod;
    base %= mod;
    while (exp) {
        if (exp & 1) res = (uint64_t)(((u128)res * (u128)base) % mod);
        base = (uint64_t)(((u128)base * (u128)base) % mod);
        exp >>= 1;
    }
    return res;
}

static inline uint64_t pm_inv(uint64_t a, const PMCtx *mc) {
    uint64_t res = 1, base = a, exp = mc->p - 2;
    while (exp) {
        if (exp & 1) res = pm_mul(res, base, mc);
        base = pm_mul(base, base, mc);
        exp >>= 1;
    }
    return res;
}

static inline uint64_t r_add(uint64_t a, uint64_t b, uint64_t r) {
    uint64_t s = a + b;
    return (s >= r) ? (s - r) : s;
}

static inline uint64_t r_sub(uint64_t a, uint64_t b, uint64_t r) {
    return (a >= b) ? (a - b) : (a + r - b);
}

static inline uint64_t r_neg(uint64_t a, uint64_t r) {
    return a == 0 ? 0 : (r - a);
}

static inline uint64_t r_mul(uint64_t a, uint64_t b, uint64_t r) {
    return (uint64_t)(((u128)a * (u128)b) % r);
}

static inline uint64_t r_mont_redc(u128 t, uint64_t r, uint64_t ninv) {
    uint64_t m = (uint64_t)t * ninv;
    uint64_t res = (uint64_t)((t + (u128)m * (u128)r) >> 64);
    return (res >= r) ? (res - r) : res;
}

static inline uint64_t r_mont_mul(uint64_t a, uint64_t b, uint64_t r, uint64_t ninv) {
    return r_mont_redc((u128)a * (u128)b, r, ninv);
}

typedef struct { uint64_t x, y; int inf; } ECPt;

static ECPt ec_add_s(ECPt P, ECPt Q, const PMCtx *mc) {
    if (P.inf) return Q;
    if (Q.inf) return P;
    uint64_t p = mc->p;
    uint64_t lam;
    if (P.x == Q.x) {
        if (pm_add(P.y, Q.y, p) == 0) { ECPt O = {0, 0, 1}; return O; }
        uint64_t xx = pm_mul(P.x, P.x, mc);
        uint64_t num = pm_add(pm_add(xx, xx, p), xx, p);
        uint64_t den = pm_add(P.y, P.y, p);
        lam = pm_mul(num, pm_inv(den, mc), mc);
    } else {
        lam = pm_mul(pm_sub(Q.y, P.y, p), pm_inv(pm_sub(Q.x, P.x, p), mc), mc);
    }
    uint64_t x3 = pm_sub(pm_sub(pm_mul(lam, lam, mc), P.x, p), Q.x, p);
    uint64_t y3 = pm_sub(pm_mul(lam, pm_sub(P.x, x3, p), mc), P.y, p);
    ECPt R = {x3, y3, 0};
    return R;
}

static ECPt ec_mul_s(uint64_t k, ECPt P, const PMCtx *mc) {
    k %= mc->r;
    ECPt res = {0, 0, 1}, cur = P;
    while (k) {
        if (k & 1) res = ec_add_s(res, cur, mc);
        cur = ec_add_s(cur, cur, mc);
        k >>= 1;
    }
    return res;
}

static inline void canon_g6(uint64_t *x, uint64_t *y, uint64_t *a, uint64_t *b, const PMCtx *mc) {
    uint64_t x0 = *x;
    uint64_t x1 = pm_mul(x0, mc->beta, mc);
    uint64_t x2 = pm_mul(x0, mc->beta2, mc);
    uint64_t cx;
    int e;
    if (x0 <= x1 && x0 <= x2) { cx = x0; e = 0; }
    else if (x1 <= x2) { cx = x1; e = 1; }
    else { cx = x2; e = 2; }
    uint64_t cy = *y;
    int neg = 0;
    if (cy > mc->half_p) {
        cy = mc->p - cy;
        neg = 1;
    }
    *x = cx;
    *y = cy;
    uint64_t r = mc->r;
    if (e == 0) {
        if (neg) { *a = r_neg(*a, r); *b = r_neg(*b, r); }
    } else {
        uint64_t lm = (e == 1) ? mc->lam_m : mc->lam2_m;
        uint64_t na = r_mont_mul(*a, lm, r, mc->r_ninv);
        uint64_t nb = r_mont_mul(*b, lm, r, mc->r_ninv);
        if (neg) { na = r_neg(na, r); nb = r_neg(nb, r); }
        *a = na; *b = nb;
    }
}

typedef struct {
    uint64_t key; /* cx + 1, 0 = empty */
    uint64_t a;
    uint64_t b;
} DPEntry;

typedef struct {
    DPEntry *tab;
    size_t mask;
    size_t count;
    size_t cap;
} DPTable;

static void dp_init(DPTable *t, size_t cap_pow2) {
    t->cap = (size_t)1 << cap_pow2;
    t->mask = t->cap - 1;
    t->count = 0;
    t->tab = (DPEntry *)calloc(t->cap, sizeof(DPEntry));
}

static void dp_free(DPTable *t) {
    free(t->tab);
    t->tab = NULL;
}

static void dp_grow(DPTable *t) {
    size_t ncap = t->cap * 2;
    DPEntry *ntab = (DPEntry *)calloc(ncap, sizeof(DPEntry));
    size_t nmask = ncap - 1;
    for (size_t i = 0; i < t->cap; i++) {
        if (t->tab[i].key != 0) {
            size_t pos = ((t->tab[i].key * 0x9e3779b97f4a7c15ULL) >> 32) & nmask;
            while (ntab[pos].key != 0) pos = (pos + 1) & nmask;
            ntab[pos] = t->tab[i];
        }
    }
    free(t->tab);
    t->tab = ntab;
    t->cap = ncap;
    t->mask = nmask;
}

static inline int dp_hit(DPTable *t, uint64_t cx, uint64_t a, uint64_t b, uint64_t *oa, uint64_t *ob) {
    if ((t->count + 1) * 10 >= t->cap * 7) dp_grow(t);
    uint64_t k = cx + 1ULL;
    size_t pos = ((k * 0x9e3779b97f4a7c15ULL) >> 32) & t->mask;
    while (t->tab[pos].key != 0) {
        if (t->tab[pos].key == k) {
            *oa = t->tab[pos].a;
            *ob = t->tab[pos].b;
            return 1;
        }
        pos = (pos + 1) & t->mask;
    }
    t->tab[pos].key = k;
    t->tab[pos].a = a;
    t->tab[pos].b = b;
    t->count++;
    return 0;
}

#define W_WALK 64
#define J_TAB 256
#define HIST_SZ 32
#define HIST_MASK 31

typedef struct {
    uint64_t cx, a, b;
} DPRec;

static void run_one(int id, int ci, int ti, int bits, uint64_t c, uint64_t p, uint64_t b,
                    uint64_t r, uint64_t px, uint64_t py, uint64_t beta, uint64_t lam,
                    uint64_t sec, int db, int emode, uint64_t sj, uint64_t sw,
                    int trace_steps, int do_dp_replay) {
    PMCtx mc;
    mc.bits = bits;
    mc.c = c;
    mc.mask = (1ULL << bits) - 1ULL;
    mc.p = p;
    mc.r = r;
    mc.b = b;
    mc.beta = beta;
    mc.beta2 = pm_mul(beta, beta, &mc);
    mc.lam = lam;
    mc.lam2 = r_mul(lam, lam, r);
    uint64_t rinv = 1;
    for (int i = 0; i < 6; i++) rinv *= 2 - r * rinv;
    mc.r_ninv = (uint64_t)(0ULL - rinv);
    uint64_t r_one = (uint64_t)(((u128)1 << 64) % r);
    mc.r_r2 = (uint64_t)(((u128)r_one * (u128)r_one) % r);
    mc.lam_m = r_mont_mul(lam, mc.r_r2, r, mc.r_ninv);
    mc.lam2_m = r_mont_mul(mc.lam2, mc.r_r2, r, mc.r_ninv);
    mc.neg1_m = r_neg(r_one, r);
    mc.half_p = p >> 1;

    ECPt P = { px, py, 0 };
    ECPt Q = ec_mul_s(sec, P, &mc);

    /* Setup jump table (excluded from walk timer!) */
    uint64_t jx[J_TAB], jy[J_TAB], ja[J_TAB], jb[J_TAB];
    uint64_t rng_j = sj;
    for (int i = 0; i < J_TAB; i++) {
        uint64_t da = 1ULL + (splitmix64(&rng_j) % (r - 1ULL));
        uint64_t db_s = 1ULL + (splitmix64(&rng_j) % (r - 1ULL));
        ECPt pt = ec_add_s(ec_mul_s(da, P, &mc), ec_mul_s(db_s, Q, &mc), &mc);
        while (pt.inf) {
            da = 1ULL + (splitmix64(&rng_j) % (r - 1ULL));
            pt = ec_add_s(ec_mul_s(da, P, &mc), ec_mul_s(db_s, Q, &mc), &mc);
        }
        jx[i] = pt.x; jy[i] = pt.y; ja[i] = da; jb[i] = db_s;
    }

    /* Setup W=64 walkers (excluded from walk timer!) */
    uint64_t rng_w = sw;
    uint64_t wx[W_WALK], wy[W_WALK], wa[W_WALK], wb[W_WALK];
    uint64_t hist[W_WALK][HIST_SZ];
    int last_idx[W_WALK];
    int hlen[W_WALK], hpos[W_WALK];
    uint64_t tlen[W_WALK];
    for (int w = 0; w < W_WALK; w++) {
        uint64_t a0 = 1ULL + (splitmix64(&rng_w) % (r - 1ULL));
        uint64_t b0 = 1ULL + (splitmix64(&rng_w) % (r - 1ULL));
        ECPt pt = ec_add_s(ec_mul_s(a0, P, &mc), ec_mul_s(b0, Q, &mc), &mc);
        while (pt.inf) {
            a0 = 1ULL + (splitmix64(&rng_w) % (r - 1ULL));
            pt = ec_add_s(ec_mul_s(a0, P, &mc), ec_mul_s(b0, Q, &mc), &mc);
        }
        canon_g6(&pt.x, &pt.y, &a0, &b0, &mc);
        wx[w] = pt.x; wy[w] = pt.y; wa[w] = a0; wb[w] = b0;
        hlen[w] = 1; hpos[w] = 0; hist[w][0] = pt.x; tlen[w] = 0; last_idx[w] = 0;
    }

    DPTable dpt;
    dp_init(&dpt, 6); /* 64 entries = 1,536 bytes; grows dynamically as needed */

    DPRec *dp_log = NULL;
    size_t dp_log_cap = 0, dp_log_n = 0;
    if (do_dp_replay) {
        dp_log_cap = 4096;
        dp_log = (DPRec *)malloc(dp_log_cap * sizeof(DPRec));
    }

    uint64_t dp_mask = (db == 0) ? 0ULL : ((1ULL << db) - 1ULL);
    uint64_t trail_cap = 40ULL * (1ULL << db);
    uint64_t max_adds = 20000000000ULL;

    uint64_t total_adds = 0, escapes = 0, cap_restarts = 0, dp_hits = 0, use_hits = 0;
    uint64_t rec_k = 0;
    int solved = 0;
    uint64_t dx[W_WALK], prod[W_WALK], inv_arr[W_WALK];
    uint64_t spx[W_WALK], spy[W_WALK], sa_arr[W_WALK], sb_arr[W_WALK];
    int slow[W_WALK];

    /* Start BOTH timers strictly AFTER all setup! Zero inner-loop stopwatch calls! */
    uint64_t wt0 = mono_ns();
    uint64_t ct0 = cpu_ns();

    while (!solved && total_adds < max_adds) {
        for (int w = 0; w < W_WALK; w++) {
            uint64_t rx = wx[w];
            int lim = hlen[w] - 1;
            if (lim > 16) lim = 16;
            int lag = 0;
            int hp = hpos[w];
            const uint64_t *hw = hist[w];
            for (int l = 2; l <= lim; l++) {
                if (hw[(hp - l) & HIST_MASK] == rx) { lag = l; break; }
            }
            int idx = (int)(hash_x(rx) & (J_TAB - 1));
            if (lag != 0) {
                escapes++;
                if (emode == 0) {
                    idx = (last_idx[w] + 1) & (J_TAB - 1);
                    hlen[w] = 1; hpos[w] = 0; hist[w][0] = rx;
                } else if (emode == 1) {
                    idx = (int)(splitmix64(&rng_w) & (J_TAB - 1));
                } else if (emode == 2) {
                    int shift = 1 + (int)(hash_x(escapes) % (J_TAB - 1));
                    idx = (last_idx[w] + shift) & (J_TAB - 1);
                    hlen[w] = 1; hpos[w] = 0; hist[w][0] = rx;
                } else {
                    idx = (idx + 1) & (J_TAB - 1);
                }
            }
            last_idx[w] = idx;
            if (trace_steps > 0 && w == 0) {
                fprintf(stderr, "T rx=%llu ry=%llu a=%llu b=%llu lag=%d idx=%d\n",
                        (unsigned long long)rx, (unsigned long long)wy[w],
                        (unsigned long long)wa[w], (unsigned long long)wb[w], lag, idx);
                trace_steps--;
            }
            uint64_t sx = jx[idx];
            spx[w] = sx; spy[w] = jy[idx]; sa_arr[w] = ja[idx]; sb_arr[w] = jb[idx];
            if (rx == sx) { slow[w] = 1; dx[w] = 1; }
            else { slow[w] = 0; dx[w] = pm_sub(sx, rx, p); }
        }

        prod[0] = dx[0];
        for (int w = 1; w < W_WALK; w++) prod[w] = pm_mul(prod[w - 1], dx[w], &mc);
        uint64_t inv_all = pm_inv(prod[W_WALK - 1], &mc);
        for (int w = W_WALK - 1; w >= 1; w--) {
            inv_arr[w] = pm_mul(inv_all, prod[w - 1], &mc);
            inv_all = pm_mul(inv_all, dx[w], &mc);
        }
        inv_arr[0] = inv_all;

        for (int w = 0; w < W_WALK; w++) {
            uint64_t nx, ny, na, nb;
            int restart = 0;
            if (!slow[w]) {
                uint64_t dy = pm_sub(spy[w], wy[w], p);
                uint64_t lm = pm_mul(dy, inv_arr[w], &mc);
                nx = pm_sub(pm_sub(pm_mul(lm, lm, &mc), wx[w], p), spx[w], p);
                ny = pm_sub(pm_mul(lm, pm_sub(wx[w], nx, p), &mc), wy[w], p);
                na = r_add(wa[w], sa_arr[w], r);
                nb = r_add(wb[w], sb_arr[w], r);
            } else {
                ECPt cur = {wx[w], wy[w], 0}, sp = {spx[w], spy[w], 0};
                ECPt res = ec_add_s(cur, sp, &mc);
                if (res.inf) { restart = 1; nx = ny = na = nb = 0; }
                else {
                    nx = res.x; ny = res.y;
                    na = r_add(wa[w], sa_arr[w], r);
                    nb = r_add(wb[w], sb_arr[w], r);
                }
            }
            total_adds++;
            tlen[w]++;
            if (!restart) {
                canon_g6(&nx, &ny, &na, &nb, &mc);
                wx[w] = nx; wy[w] = ny; wa[w] = na; wb[w] = nb;
                int nhp = (hpos[w] + 1) & HIST_MASK;
                hpos[w] = nhp; hist[w][nhp] = nx;
                if (hlen[w] < 17) hlen[w]++;
                if ((nx & dp_mask) == 0ULL) {
                    dp_hits++;
                    if (do_dp_replay) {
                        if (dp_log_n >= dp_log_cap) {
                            dp_log_cap *= 2;
                            dp_log = (DPRec *)realloc(dp_log, dp_log_cap * sizeof(DPRec));
                        }
                        dp_log[dp_log_n++] = (DPRec){nx, na, nb};
                    }
                    uint64_t oa, ob;
                    if (dp_hit(&dpt, nx, na, nb, &oa, &ob)) {
                        if (ob != nb) {
                            uint64_t num = r_sub(oa, na, r);
                            uint64_t den = r_sub(nb, ob, r);
                            rec_k = r_mul(num, mod_pow64(den, r - 2, r), r);
                            solved = 1;
                            break;
                        } else {
                            use_hits++;
                            restart = 1;
                        }
                    } else {
                        tlen[w] = 0;
                    }
                } else if (tlen[w] >= trail_cap) {
                    cap_restarts++;
                    restart = 1;
                }
            }
            if (restart) {
                uint64_t a0 = 1ULL + (splitmix64(&rng_w) % (r - 1ULL));
                uint64_t b0 = 1ULL + (splitmix64(&rng_w) % (r - 1ULL));
                ECPt pt = ec_add_s(ec_mul_s(a0, P, &mc), ec_mul_s(b0, Q, &mc), &mc);
                while (pt.inf) {
                    a0 = 1ULL + (splitmix64(&rng_w) % (r - 1ULL));
                    pt = ec_add_s(ec_mul_s(a0, P, &mc), ec_mul_s(b0, Q, &mc), &mc);
                }
                canon_g6(&pt.x, &pt.y, &a0, &b0, &mc);
                wx[w] = pt.x; wy[w] = pt.y; wa[w] = a0; wb[w] = b0;
                hlen[w] = 1; hpos[w] = 0; hist[w][0] = pt.x; tlen[w] = 0; last_idx[w] = 0;
            }
        }
    }

    uint64_t ct1 = cpu_ns();
    uint64_t wt1 = mono_ns();
    uint64_t res_bytes = (uint64_t)dpt.cap * sizeof(DPEntry);
    uint64_t dp_entries = (uint64_t)dpt.count;
    dp_free(&dpt);

    /* Optional isolated DP-table replay timing (zero walk stopwatch distortion!) */
    uint64_t dp_replay_ns = 0;
    if (do_dp_replay) {
        DPTable rpt;
        dp_init(&rpt, 6);
        uint64_t dt0 = mono_ns();
        volatile uint64_t sink = 0;
        for (size_t i = 0; i < dp_log_n; i++) {
            uint64_t oa, ob;
            if (dp_hit(&rpt, dp_log[i].cx, dp_log[i].a, dp_log[i].b, &oa, &ob)) sink += oa;
        }
        uint64_t dt1 = mono_ns();
        (void)sink;
        dp_replay_ns = dt1 - dt0;
        dp_free(&rpt);
        free(dp_log);
    }

    printf("%d %d %d %d %d %d %d %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu\n",
           id, ci, ti, bits, db, emode, solved,
           (unsigned long long)total_adds,
           (unsigned long long)rec_k,
           (unsigned long long)(wt1 - wt0),
           (unsigned long long)(ct1 - ct0),
           (unsigned long long)dp_replay_ns,
           (unsigned long long)res_bytes,
           (unsigned long long)dp_entries,
           (unsigned long long)dp_hits,
           (unsigned long long)escapes,
           (unsigned long long)cap_restarts,
           (unsigned long long)use_hits);
}

int main(int argc, char **argv) {
    int trace_steps = (argc >= 2) ? atoi(argv[1]) : 0;
    int do_dp_replay = (argc >= 3) ? atoi(argv[2]) : 0;
    int id, ci, ti, bits, db, em;
    uint64_t c, p, b, r, px, py, beta, lam, sec, sj, sw;
    while (scanf("%d %d %d %d %d %d %llu %llu %llu %llu %llu %llu %llu %llu %llu %llx %llx",
                 &id, &ci, &ti, &bits, &db, &em,
                 (unsigned long long *)&c, (unsigned long long *)&p,
                 (unsigned long long *)&b, (unsigned long long *)&r,
                 (unsigned long long *)&px, (unsigned long long *)&py,
                 (unsigned long long *)&beta, (unsigned long long *)&lam,
                 (unsigned long long *)&sec,
                 (unsigned long long *)&sj, (unsigned long long *)&sw) == 17) {
        run_one(id, ci, ti, bits, c, p, b, r, px, py, beta, lam, sec, db, em, sj, sw, trace_steps, do_dp_replay);
    }
    return 0;
}
