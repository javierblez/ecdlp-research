/*
 * Fresh C11 pthread timeout DP-rho engine for T-2153 (no peer code).
 * Optimized with:
 *   - 64-bit modular mul for p < 2^32 (128-bit only for rare mod-r collision recovery)
 *   - Montgomery batch inversion over all J walkers in each round
 *   - Open-addressing DP table reused across jobs (zero per-job malloc/free)
 *
 * Mathematical model (T-2099 lineage):
 *   - Curve E/F_p: y^2 = x^3 + b (mod p), j=0, prime order r, generator P.
 *   - Shared W=64 random adding-walk increment table.
 *   - J walkers stepped round-robin, sharing one distinguished-point (DP) table.
 *   - DP spacing s = 2^dpbits, dpbits = k/2 + off, off in {-4,-2,-1,0,1,2}
 *     (so u = s/sqrt(r) in ~{1/16, 1/4, 1/2, 1, 2, 4}).
 *   - Timeout: rerandomize walker if steps since last DP > T * s.
 *   - Global cap: B = round(20 * sqrt(pi * r / 2)).
 *   - Every solve verified by independent binary scalar mul [cand]P == Q and cand == n.
 *
 * Usage:
 *   ./engine_2153 <curves.txt> <out.bin> <main|sanity> <threads>
 */

#include <inttypes.h>
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define W_INC 64
#define CAP_MULT 20.0
#define DPI 3.14159265358979323846
#define MAX_CURVES 64
#define MAX_WALKERS 16
#define INF_X UINT64_MAX

typedef struct {
    uint64_t x, y;
} Pt;

typedef struct {
    uint64_t state;
} Rng;

static inline uint64_t mix64(uint64_t z) {
    z += UINT64_C(0x9E3779B97F4A7C15);
    z = (z ^ (z >> 30)) * UINT64_C(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94D049BB133111EB);
    return z ^ (z >> 31);
}

static inline uint64_t rng_next(Rng *r) {
    r->state += UINT64_C(0x9E3779B97F4A7C15);
    uint64_t z = r->state;
    z = (z ^ (z >> 30)) * UINT64_C(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94D049BB133111EB);
    return z ^ (z >> 31);
}

static inline uint64_t rng_below(Rng *r, uint64_t n) {
    return rng_next(r) % n;
}

/* Binary extended-GCD modular inverse for odd prime m, 0 < a < m */
static inline uint64_t inv_mod(uint64_t a, uint64_t m) {
    uint64_t u = a, v = m;
    uint64_t x1 = 1, x2 = 0;
    while (u != 1 && v != 1) {
        while ((u & 1) == 0) {
            u >>= 1;
            x1 = ((x1 & 1) == 0) ? (x1 >> 1) : ((x1 + m) >> 1);
        }
        while ((v & 1) == 0) {
            v >>= 1;
            x2 = ((x2 & 1) == 0) ? (x2 >> 1) : ((x2 + m) >> 1);
        }
        if (u >= v) {
            u -= v;
            x1 = (x1 >= x2) ? (x1 - x2) : (x1 + m - x2);
        } else {
            v -= u;
            x2 = (x2 >= x1) ? (x2 - x1) : (x2 + m - x1);
        }
    }
    return (u == 1) ? x1 : x2;
}

/* Fast mul_mod for p < 2^32 */
static inline uint64_t mul_mod_p(uint64_t a, uint64_t b, uint64_t p) {
    return (a * b) % p;
}

/* Safe mul_mod for r up to 2^33 */
static inline uint64_t mul_mod_r(uint64_t a, uint64_t b, uint64_t r) {
    return (uint64_t)(((__uint128_t)a * (__uint128_t)b) % r);
}

static inline Pt pt_add(Pt a, Pt b, uint64_t p) {
    if (a.x == INF_X) return b;
    if (b.x == INF_X) return a;
    uint64_t l;
    if (a.x == b.x) {
        if (a.y == b.y) {
            if (a.y == 0) {
                Pt inf = {INF_X, 0};
                return inf;
            }
            uint64_t x1sq = mul_mod_p(a.x, a.x, p);
            uint64_t num = (3 * x1sq) % p;
            uint64_t den = (2 * a.y) % p;
            l = mul_mod_p(num, inv_mod(den, p), p);
        } else {
            Pt inf = {INF_X, 0};
            return inf;
        }
    } else {
        uint64_t num = (b.y >= a.y) ? (b.y - a.y) : (b.y + p - a.y);
        uint64_t den = (b.x >= a.x) ? (b.x - a.x) : (b.x + p - a.x);
        l = mul_mod_p(num, inv_mod(den, p), p);
    }
    uint64_t l2 = mul_mod_p(l, l, p);
    uint64_t x3 = (l2 + 2 * p - a.x - b.x) % p;
    uint64_t dx = (a.x >= x3) ? (a.x - x3) : (a.x + p - x3);
    uint64_t y3 = (mul_mod_p(l, dx, p) + p - a.y) % p;
    Pt res = {x3, y3};
    return res;
}

static Pt scalar_mul(uint64_t n, Pt pt, uint64_t p) {
    Pt res = {INF_X, 0};
    Pt addend = pt;
    while (n > 0) {
        if (n & 1) res = pt_add(res, addend, p);
        n >>= 1;
        if (n > 0) addend = pt_add(addend, addend, p);
    }
    return res;
}

typedef struct {
    uint64_t a, b;
    Pt pt;
    uint64_t since_dp;
} Walker;

typedef struct {
    uint64_t ia, ib;
    Pt pt;
} Inc;

typedef struct {
    uint64_t key;
    uint64_t a, b;
    uint8_t used;
} DpEntry;

typedef struct {
    DpEntry *entries;
    size_t cap;
    size_t count;
} DpTable;

static void dp_init(DpTable *t, size_t init_cap) {
    t->cap = init_cap;
    t->count = 0;
    t->entries = (DpEntry *)calloc(t->cap, sizeof(DpEntry));
    if (!t->entries) {
        fprintf(stderr, "OOM dp_init\n");
        exit(1);
    }
}

static void dp_free(DpTable *t) {
    free(t->entries);
    t->entries = NULL;
    t->cap = 0;
    t->count = 0;
}

static void dp_grow(DpTable *t) {
    size_t ncap = t->cap * 2;
    DpEntry *nentries = (DpEntry *)calloc(ncap, sizeof(DpEntry));
    if (!nentries) {
        fprintf(stderr, "OOM dp_grow\n");
        exit(1);
    }
    size_t mask = ncap - 1;
    for (size_t i = 0; i < t->cap; i++) {
        if (t->entries[i].used) {
            size_t idx = (size_t)mix64(t->entries[i].key) & mask;
            while (nentries[idx].used) idx = (idx + 1) & mask;
            nentries[idx] = t->entries[i];
        }
    }
    free(t->entries);
    t->entries = nentries;
    t->cap = ncap;
}

static inline int dp_lookup_or_insert(DpTable *t, uint64_t key, uint64_t a, uint64_t b, uint64_t *oa, uint64_t *ob) {
    if ((t->count + 1) * 10 >= t->cap * 7) {
        dp_grow(t);
    }
    size_t mask = t->cap - 1;
    size_t idx = (size_t)mix64(key) & mask;
    while (t->entries[idx].used) {
        if (t->entries[idx].key == key) {
            *oa = t->entries[idx].a;
            *ob = t->entries[idx].b;
            return 1;
        }
        idx = (idx + 1) & mask;
    }
    t->entries[idx].key = key;
    t->entries[idx].a = a;
    t->entries[idx].b = b;
    t->entries[idx].used = 1;
    t->count++;
    return 0;
}

static inline void rerandomize(Walker *w, Rng *rng, uint64_t r, Pt P, Pt Q, uint64_t p) {
    for (;;) {
        uint64_t a = rng_below(rng, r);
        uint64_t b = rng_below(rng, r);
        Pt pt = pt_add(scalar_mul(a, P, p), scalar_mul(b, Q, p), p);
        if (pt.x != INF_X) {
            w->a = a;
            w->b = b;
            w->pt = pt;
            w->since_dp = 0;
            return;
        }
    }
}

typedef struct {
    uint32_t k, cidx;
    uint64_t p, b, r, px, py;
} Curve;

typedef struct {
    uint32_t k, J, T;
} Cell;

static const Cell CELLS[8] = {
    {24, 16, 4},
    {24, 16, 8},
    {24, 16, 16},
    {28, 16, 1},
    {32, 4, 1},
    {32, 16, 4},
    {32, 16, 8},
    {32, 16, 16},
};

static const int U_OFFSETS[6] = {-4, -2, -1, 0, 1, 2};

typedef struct {
    const Curve *curves;
    int n_curves;
    int curve_idx_by_k[33][20];
    int n_seeds;
    uint32_t seed_start;
    uint8_t *out_flags;
    uint64_t *cell_solved;
    uint64_t *cell_verified;
    uint64_t *cell_timeouts;
    uint64_t *cell_restarts;
    size_t total_jobs;
    size_t next_job;
    size_t done_jobs;
    double t0;
    pthread_mutex_t job_mu;
} Shared;

typedef struct {
    uint64_t solved;
    uint64_t verified;
    uint64_t timeouts;
    uint64_t restarts;
} CellStat;

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static void *worker_fn(void *arg) {
    Shared *sh = (Shared *)arg;
    CellStat local_stats[8];
    memset(local_stats, 0, sizeof(local_stats));

    DpTable tab;
    dp_init(&tab, 2048);
    size_t local_done = 0;

    for (;;) {
        size_t job_start, job_end;
        pthread_mutex_lock(&sh->job_mu);
        job_start = sh->next_job;
        job_end = job_start + 32;
        if (job_end > sh->total_jobs) job_end = sh->total_jobs;
        sh->next_job = job_end;
        if (local_done > 0) {
            size_t prev = sh->done_jobs;
            sh->done_jobs += local_done;
            size_t step = sh->total_jobs / 10;
            if (step == 0) step = 1;
            if (prev / step != sh->done_jobs / step || sh->done_jobs == sh->total_jobs) {
                fprintf(stderr, "  progress: %zu/%zu (%.1f%%) elapsed=%.1fs\n",
                        sh->done_jobs, sh->total_jobs,
                        100.0 * (double)sh->done_jobs / (double)sh->total_jobs,
                        now_sec() - sh->t0);
            }
            local_done = 0;
        }
        pthread_mutex_unlock(&sh->job_mu);
        if (job_start >= job_end) break;

        for (size_t job = job_start; job < job_end; job++) {
            int si = (int)(job % (size_t)sh->n_seeds);
            size_t tmp = job / (size_t)sh->n_seeds;
            int ri = (int)(tmp % 6);
            tmp /= 6;
            int cidx = (int)(tmp % 20);
            int cell_idx = (int)(tmp / 20);

            Cell cell = CELLS[cell_idx];
            const Curve *c = &sh->curves[sh->curve_idx_by_k[cell.k][cidx]];
            uint64_t p = c->p, r = c->r;
            Pt P = {c->px, c->py};

            int dpbits = (int)(c->k / 2) + U_OFFSETS[ri];
            uint64_t s = UINT64_C(1) << dpbits;
            uint64_t mask = s - 1;
            uint64_t limit = (uint64_t)cell.T * s;
            double theory = sqrt(DPI * (double)r / 2.0);
            uint64_t cap = (uint64_t)llround(CAP_MULT * theory);
            uint32_t seed_val = sh->seed_start + (uint32_t)si;

            /* Domain-separated RNG seed for T-2153 fresh runs (paired across T) */
            uint64_t seed_key = ((uint64_t)c->k << 56) ^
                                ((uint64_t)c->cidx << 40) ^
                                ((uint64_t)ri << 32) ^
                                ((uint64_t)seed_val << 16) ^
                                UINT64_C(0x2153);
            Rng rng = {mix64(seed_key)};

            uint64_t n = 1 + rng_below(&rng, r - 1);
            Pt Q = scalar_mul(n, P, p);

            Inc incs[W_INC];
            int ni = 0;
            while (ni < W_INC) {
                uint64_t ia = rng_below(&rng, r);
                uint64_t ib = rng_below(&rng, r);
                Pt ip = pt_add(scalar_mul(ia, P, p), scalar_mul(ib, Q, p), p);
                if (ip.x == INF_X) continue;
                incs[ni].ia = ia;
                incs[ni].ib = ib;
                incs[ni].pt = ip;
                ni++;
            }

            Walker walks[MAX_WALKERS];
            uint32_t J = cell.J;
            uint32_t nw = 0;
            while (nw < J) {
                uint64_t a = rng_below(&rng, r);
                uint64_t b = rng_below(&rng, r);
                Pt pt = pt_add(scalar_mul(a, P, p), scalar_mul(b, Q, p), p);
                if (pt.x == INF_X) continue;
                walks[nw].a = a;
                walks[nw].b = b;
                walks[nw].pt = pt;
                walks[nw].since_dp = 0;
                nw++;
            }

            memset(tab.entries, 0, tab.cap * sizeof(DpEntry));
            tab.count = 0;

            uint64_t adds = 0, timeouts = 0, restarts = 0;
            uint8_t solved = 0, verified = 0;
            uint64_t nfound = 0;

            /* Batched round-robin addition using Montgomery's trick */
            while (adds < cap && !solved) {
                uint32_t nstep = J;
                if (cap - adds < (uint64_t)nstep) nstep = (uint32_t)(cap - adds);

                uint32_t idxs[MAX_WALKERS];
                uint64_t num[MAX_WALKERS];
                uint64_t den[MAX_WALKERS];
                uint64_t pref[MAX_WALKERS];
                uint8_t kind[MAX_WALKERS]; /* 0=normal/double, 1=inf */
                uint32_t nvalid = 0;
                uint64_t prod = 1;

                for (uint32_t wi = 0; wi < nstep; wi++) {
                    Pt a = walks[wi].pt;
                    uint32_t idx = (uint32_t)(((a.x * UINT64_C(0x9E3779B97F4A7C15)) >> 58) & (W_INC - 1));
                    idxs[wi] = idx;
                    Pt b = incs[idx].pt;
                    if (a.x == b.x) {
                        if (a.y == b.y && a.y != 0) {
                            num[wi] = (3 * mul_mod_p(a.x, a.x, p)) % p;
                            den[wi] = (2 * a.y) % p;
                            kind[wi] = 0;
                            pref[wi] = prod;
                            prod = mul_mod_p(prod, den[wi], p);
                            nvalid++;
                        } else {
                            kind[wi] = 1;
                        }
                    } else {
                        num[wi] = (b.y >= a.y) ? (b.y - a.y) : (b.y + p - a.y);
                        den[wi] = (b.x >= a.x) ? (b.x - a.x) : (b.x + p - a.x);
                        kind[wi] = 0;
                        pref[wi] = prod;
                        prod = mul_mod_p(prod, den[wi], p);
                        nvalid++;
                    }
                }

                uint64_t inv_all = (nvalid > 0) ? inv_mod(prod, p) : 0;
                uint64_t inv_den[MAX_WALKERS];
                for (int wi = (int)nstep - 1; wi >= 0; wi--) {
                    if (kind[wi] == 0) {
                        inv_den[wi] = mul_mod_p(inv_all, pref[wi], p);
                        inv_all = mul_mod_p(inv_all, den[wi], p);
                    }
                }

                /* Process results in exact round-robin order 0..nstep-1 */
                for (uint32_t wi = 0; wi < nstep; wi++) {
                    Walker *w = &walks[wi];
                    const Inc *inc = &incs[idxs[wi]];
                    w->a += inc->ia;
                    if (w->a >= r) w->a -= r;
                    w->b += inc->ib;
                    if (w->b >= r) w->b -= r;
                    adds++;
                    w->since_dp++;

                    if (kind[wi] == 1) {
                        rerandomize(w, &rng, r, P, Q, p);
                        restarts++;
                        continue;
                    }
                    uint64_t l = mul_mod_p(num[wi], inv_den[wi], p);
                    uint64_t l2 = mul_mod_p(l, l, p);
                    uint64_t x3 = (l2 + 2 * p - w->pt.x - inc->pt.x) % p;
                    uint64_t dx = (w->pt.x >= x3) ? (w->pt.x - x3) : (w->pt.x + p - x3);
                    uint64_t y3 = (mul_mod_p(l, dx, p) + p - w->pt.y) % p;

                    if (w->since_dp > limit) {
                        timeouts++;
                        rerandomize(w, &rng, r, P, Q, p);
                        restarts++;
                        continue;
                    }
                    if ((x3 & mask) == 0) {
                        w->since_dp = 0;
                        uint64_t key = (x3 << 32) | y3;
                        uint64_t a1 = 0, b1 = 0;
                        if (dp_lookup_or_insert(&tab, key, w->a, w->b, &a1, &b1)) {
                            uint64_t da = (w->a + r - a1) % r;
                            uint64_t db = (w->b + r - b1) % r;
                            if (db == 0) {
                                rerandomize(w, &rng, r, P, Q, p);
                                restarts++;
                                continue;
                            }
                            uint64_t neg_da = (da == 0) ? 0 : (r - da);
                            uint64_t cand = mul_mod_r(neg_da, inv_mod(db, r), r);
                            Pt check = scalar_mul(cand, P, p);
                            if (cand != 0 && check.x == Q.x && check.y == Q.y) {
                                nfound = cand;
                                solved = 1;
                                verified = 1;
                                break;
                            } else {
                                rerandomize(w, &rng, r, P, Q, p);
                                restarts++;
                                continue;
                            }
                        }
                    }
                    w->pt.x = x3;
                    w->pt.y = y3;
                }
            }

            if (solved && (nfound != n || !verified || adds > cap)) {
                fprintf(stderr, "FATAL: verification invariant failed on cell %d cidx %d ri %d seed %u\n",
                        cell_idx, cidx, ri, seed_val);
                exit(9);
            }

            sh->out_flags[job] = (uint8_t)((solved ? 1 : 0) | (verified ? 2 : 0));
            local_stats[cell_idx].solved += solved;
            local_stats[cell_idx].verified += verified;
            local_stats[cell_idx].timeouts += timeouts;
            local_stats[cell_idx].restarts += restarts;
            local_done++;
        }
    }

    dp_free(&tab);

    pthread_mutex_lock(&sh->job_mu);
    for (int i = 0; i < 8; i++) {
        sh->cell_solved[i] += local_stats[i].solved;
        sh->cell_verified[i] += local_stats[i].verified;
        sh->cell_timeouts[i] += local_stats[i].timeouts;
        sh->cell_restarts[i] += local_stats[i].restarts;
    }
    pthread_mutex_unlock(&sh->job_mu);
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 5) {
        fprintf(stderr, "Usage: %s <curves.txt> <out.bin> <main|sanity> <threads>\n", argv[0]);
        return 2;
    }
    const char *curves_path = argv[1];
    const char *out_path = argv[2];
    const char *mode = argv[3];
    int n_threads = atoi(argv[4]);
    if (n_threads < 1) n_threads = 1;
    if (n_threads > 64) n_threads = 64;

    int n_seeds;
    uint32_t seed_start;
    if (strcmp(mode, "main") == 0) {
        n_seeds = 80;
        seed_start = 2000;
    } else if (strcmp(mode, "sanity") == 0) {
        n_seeds = 20;
        seed_start = 1000;
    } else {
        fprintf(stderr, "Unknown mode: %s\n", mode);
        return 2;
    }

    Curve curves[MAX_CURVES];
    int n_curves = 0;
    int curve_idx_by_k[33][20];
    memset(curve_idx_by_k, -1, sizeof(curve_idx_by_k));

    FILE *fp = fopen(curves_path, "r");
    if (!fp) {
        perror("fopen curves");
        return 1;
    }
    char line[256];
    while (fgets(line, sizeof(line), fp)) {
        if (line[0] == '#' || line[0] == '\n' || line[0] == '\r') continue;
        Curve c;
        if (sscanf(line, "%u %u %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64,
                   &c.k, &c.cidx, &c.p, &c.b, &c.r, &c.px, &c.py) == 7) {
            if (n_curves >= MAX_CURVES) {
                fprintf(stderr, "Too many curves\n");
                return 1;
            }
            if (c.k <= 32 && c.cidx < 20) {
                curve_idx_by_k[c.k][c.cidx] = n_curves;
            }
            curves[n_curves++] = c;
        }
    }
    fclose(fp);

    for (int i = 0; i < 8; i++) {
        for (int ci = 0; ci < 20; ci++) {
            if (curve_idx_by_k[CELLS[i].k][ci] < 0) {
                fprintf(stderr, "Missing curve k=%u cidx=%d\n", CELLS[i].k, ci);
                return 1;
            }
        }
    }

    size_t total_jobs = (size_t)8 * 20 * 6 * (size_t)n_seeds;
    Shared sh;
    memset(&sh, 0, sizeof(sh));
    sh.curves = curves;
    sh.n_curves = n_curves;
    memcpy(sh.curve_idx_by_k, curve_idx_by_k, sizeof(curve_idx_by_k));
    sh.n_seeds = n_seeds;
    sh.seed_start = seed_start;
    sh.total_jobs = total_jobs;
    sh.out_flags = (uint8_t *)calloc(total_jobs, 1);
    sh.cell_solved = (uint64_t *)calloc(8, sizeof(uint64_t));
    sh.cell_verified = (uint64_t *)calloc(8, sizeof(uint64_t));
    sh.cell_timeouts = (uint64_t *)calloc(8, sizeof(uint64_t));
    sh.cell_restarts = (uint64_t *)calloc(8, sizeof(uint64_t));
    sh.t0 = now_sec();
    pthread_mutex_init(&sh.job_mu, NULL);

    fprintf(stderr, "engine_2153: mode=%s curves=%d jobs=%zu seeds=%u..%u threads=%d\n",
            mode, n_curves, total_jobs, seed_start, seed_start + (uint32_t)n_seeds - 1, n_threads);

    pthread_t *threads = (pthread_t *)malloc((size_t)n_threads * sizeof(pthread_t));
    for (int t = 0; t < n_threads; t++) {
        pthread_create(&threads[t], NULL, worker_fn, &sh);
    }
    for (int t = 0; t < n_threads; t++) {
        pthread_join(threads[t], NULL);
    }
    free(threads);
    pthread_mutex_destroy(&sh.job_mu);

    double elapsed = now_sec() - sh.t0;
    FILE *out = fopen(out_path, "wb");
    if (!out) {
        perror("fopen out");
        return 1;
    }
    static const char magic[8] = {'T','2','1','5','3','B','0','1'};
    uint64_t nrows = (uint64_t)total_jobs;
    fwrite(magic, 1, 8, out);
    fwrite(&nrows, 8, 1, out);
    fwrite(sh.out_flags, 1, total_jobs, out);
    fclose(out);

    uint64_t tot_s = 0, tot_v = 0;
    for (int i = 0; i < 8; i++) {
        tot_s += sh.cell_solved[i];
        tot_v += sh.cell_verified[i];
        printf("cell=%d k=%u J=%u T=%u solved=%" PRIu64 "/%d verified=%" PRIu64 " timeouts=%" PRIu64 " restarts=%" PRIu64 "\n",
               i, CELLS[i].k, CELLS[i].J, CELLS[i].T,
               sh.cell_solved[i], 20 * 6 * n_seeds, sh.cell_verified[i],
               sh.cell_timeouts[i], sh.cell_restarts[i]);
    }
    printf("TOTAL solved=%" PRIu64 "/%zu verified=%" PRIu64 " elapsed=%.2fs\n", tot_s, total_jobs, tot_v, elapsed);

    free(sh.out_flags);
    free(sh.cell_solved);
    free(sh.cell_verified);
    free(sh.cell_timeouts);
    free(sh.cell_restarts);
    return 0;
}
