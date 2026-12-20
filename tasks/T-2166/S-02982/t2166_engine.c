/*
 * T-2166 Fresh Multi-Threaded 44-bit Pseudo-Mersenne EC Engine
 * A=2 negation walk (canonical y <= (p-1)/2) with m independent jump tables
 * (walker w uses table w % m), J in {64, 256}, W in {16, 64}, DB in {14, 16, 18, 20}.
 * Escape modes:
 *   em = 2 (deterministic): lag-2..4 repeat -> next step uses (base + 1) & (J - 1)
 *   em = 1 (random):        lag-2..4 repeat -> next step uses uniform random index != base
 * 3-tier Brent full-state cycle rescue prevents permanent escape chases (0% FP).
 */
#include <stdint.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
#include <time.h>

#define W_MAX 64
#define M_MAX 64
#define J_MAX 256
#define MASK44 ((1ULL << 44) - 1ULL)
#define SENTINEL UINT64_MAX

typedef struct {
    int idx;
    uint64_t p, c, b, r, px, py;
} Curve;

typedef struct {
    int curve, target;
    uint64_t qx, qy, seed;
} Target;

typedef struct {
    int cell_id;
    int curve, target;
    int W, J, m, DB, em; /* em=1 random, em=2 deterministic */
} Job;

typedef struct {
    uint64_t adds, dps, entries, escapes, cap_restarts, brent_rescues, k_rec;
    int solved;
} RunRes;

static inline uint64_t add_m(uint64_t a, uint64_t b, uint64_t m) {
    uint64_t s = a + b;
    return s >= m ? s - m : s;
}

static inline uint64_t sub_m(uint64_t a, uint64_t b, uint64_t m) {
    return a >= b ? a - b : a + m - b;
}

/* Exact 44-bit pseudo-Mersenne modular multiplication for p = 2^44 - c, c < 4096 */
static inline uint64_t mul_p(uint64_t a, uint64_t b, uint64_t p, uint64_t c) {
    __uint128_t prod = (__uint128_t)a * (__uint128_t)b;
    uint64_t lo = (uint64_t)prod & MASK44;
    uint64_t hi = (uint64_t)(prod >> 44);
    uint64_t t = lo + hi * c;
    uint64_t res = (t & MASK44) + (t >> 44) * c;
    return res >= p ? res - p : res;
}

static uint64_t inv_mod(uint64_t a, uint64_t m) {
    int64_t t = 0, newt = 1;
    int64_t r = (int64_t)m, newr = (int64_t)(a % m);
    while (newr != 0) {
        int64_t q = r / newr;
        int64_t tmp = t - q * newt; t = newt; newt = tmp;
        tmp = r - q * newr; r = newr; newr = tmp;
    }
    if (t < 0) t += (int64_t)m;
    return (uint64_t)t;
}

typedef struct { uint64_t x, y; bool inf; } Point;

static Point ec_add_slow(Point A, Point B, uint64_t p, uint64_t c) {
    if (A.inf) return B;
    if (B.inf) return A;
    uint64_t lam;
    if (A.x == B.x) {
        if (add_m(A.y, B.y, p) == 0) return (Point){0, 0, true};
        uint64_t num = mul_p(3, mul_p(A.x, A.x, p, c), p, c);
        uint64_t den = add_m(A.y, A.y, p);
        lam = mul_p(num, inv_mod(den, p), p, c);
    } else {
        uint64_t num = sub_m(B.y, A.y, p);
        uint64_t den = sub_m(B.x, A.x, p);
        lam = mul_p(num, inv_mod(den, p), p, c);
    }
    uint64_t x3 = sub_m(sub_m(mul_p(lam, lam, p, c), A.x, p), B.x, p);
    uint64_t y3 = sub_m(mul_p(lam, sub_m(A.x, x3, p), p, c), A.y, p);
    return (Point){x3, y3, false};
}

static Point ec_mul_slow(uint64_t k, Point P, uint64_t p, uint64_t c) {
    Point acc = {0, 0, true};
    Point base = P;
    while (k > 0) {
        if (k & 1) acc = ec_add_slow(acc, base, p, c);
        base = ec_add_slow(base, base, p, c);
        k >>= 1;
    }
    return acc;
}

typedef struct { uint64_t s; } Rng;

static inline uint64_t rng_next(Rng *r) {
    r->s += 0x9E3779B97F4A7C15ULL;
    uint64_t z = r->s;
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

static inline uint64_t rng_mod(Rng *r, uint64_t n) {
    uint64_t lim = UINT64_MAX - (UINT64_MAX % n);
    for (;;) {
        uint64_t v = rng_next(r);
        if (v < lim) return v % n;
    }
}

static inline uint32_t part_idx(uint64_t x, uint32_t j_mask) {
    uint64_t z = x * 0x9E3779B97F4A7C15ULL;
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return (uint32_t)((z ^ (z >> 31)) & j_mask);
}

typedef struct { uint64_t x, a, b; } DpSlot;
typedef struct { DpSlot *slots; size_t cap, len; } DpMap;

static void dpmap_init(DpMap *m, size_t cap) {
    m->cap = cap; m->len = 0;
    m->slots = (DpSlot *)malloc(cap * sizeof(DpSlot));
    for (size_t i = 0; i < cap; i++) m->slots[i].x = SENTINEL;
}
static void dpmap_free(DpMap *m) { free(m->slots); m->slots = NULL; }
static void dpmap_grow(DpMap *m) {
    size_t ncap = m->cap * 2;
    DpSlot *ns = (DpSlot *)malloc(ncap * sizeof(DpSlot));
    for (size_t i = 0; i < ncap; i++) ns[i].x = SENTINEL;
    size_t mask = ncap - 1;
    for (size_t i = 0; i < m->cap; i++) {
        if (m->slots[i].x != SENTINEL) {
            size_t idx = (size_t)((m->slots[i].x * 0x9E3779B97F4A7C15ULL) >> 32) & mask;
            while (ns[idx].x != SENTINEL) idx = (idx + 1) & mask;
            ns[idx] = m->slots[i];
        }
    }
    free(m->slots); m->slots = ns; m->cap = ncap;
}
static inline bool dpmap_get_or_insert(DpMap *m, uint64_t x, uint64_t a, uint64_t b, uint64_t *a0, uint64_t *b0) {
    if (m->len * 2 >= m->cap) dpmap_grow(m);
    size_t mask = m->cap - 1;
    size_t idx = (size_t)((x * 0x9E3779B97F4A7C15ULL) >> 32) & mask;
    for (;;) {
        uint64_t cur = m->slots[idx].x;
        if (cur == x) { *a0 = m->slots[idx].a; *b0 = m->slots[idx].b; return true; }
        if (cur == SENTINEL) {
            m->slots[idx].x = x; m->slots[idx].a = a; m->slots[idx].b = b; m->len++;
            return false;
        }
        idx = (idx + 1) & mask;
    }
}

/* Canonical negation fold: y <= (p-1)/2 */
static inline void fold_half(uint64_t *y, uint64_t *a, uint64_t *b, uint64_t p, uint64_t half_p, uint64_t r) {
    if (*y > half_p) {
        *y = p - *y;
        *a = (*a == 0) ? 0 : (r - *a);
        *b = (*b == 0) ? 0 : (r - *b);
    }
}

static void spawn_w(Rng *rng, const Curve *cv, Point P, Point Q, uint64_t half_p,
                    uint64_t *ox, uint64_t *oy, uint64_t *oa, uint64_t *ob) {
    for (;;) {
        uint64_t a = 1 + rng_mod(rng, cv->r - 1);
        uint64_t b = 1 + rng_mod(rng, cv->r - 1);
        Point pt = ec_add_slow(ec_mul_slow(a, P, cv->p, cv->c), ec_mul_slow(b, Q, cv->p, cv->c), cv->p, cv->c);
        if (!pt.inf) {
            fold_half(&pt.y, &a, &b, cv->p, half_p, cv->r);
            *ox = pt.x; *oy = pt.y; *oa = a; *ob = b;
            return;
        }
    }
}

static RunRes run_one(const Curve *cv, const Target *tg, const Job *jb) {
    RunRes res;
    memset(&res, 0, sizeof(res));

    const uint64_t p = cv->p, c = cv->c, r = cv->r;
    const uint64_t half_p = (p - 1ULL) >> 1;
    const Point P = {cv->px, cv->py, false};
    const Point Q = {tg->qx, tg->qy, false};
    const int W = jb->W;
    const int J = jb->J;
    const int M = jb->m;
    const int DB = jb->DB;
    const int em = jb->em;
    const uint32_t j_mask = (uint32_t)(J - 1);
    const uint64_t dp_mask = (1ULL << DB) - 1ULL;
    const double sqrtr = sqrt((double)r);
    const double x_val = (double)(1ULL << DB) / (2.0 * (double)J);
    const double cap_d = (em == 1)
        ? 40.0 * sqrt((double)M) * sqrt(1.0 + x_val) * sqrtr
        : fmax(40.0 * (double)(1ULL << DB), 40.0 * sqrt((double)M) * sqrtr);
    const uint64_t cap_limit = (uint64_t)cap_d;
    const uint64_t max_adds = 20000000000ULL;

    /* Allocate M jump tables of size J ([a_i]P + [b_i]Q jumps, group-major) */
    uint64_t *jx = (uint64_t *)malloc((size_t)(M * J) * sizeof(uint64_t));
    uint64_t *jy = (uint64_t *)malloc((size_t)(M * J) * sizeof(uint64_t));
    uint64_t *ja = (uint64_t *)malloc((size_t)(M * J) * sizeof(uint64_t));
    uint64_t *jb_t = (uint64_t *)malloc((size_t)(M * J) * sizeof(uint64_t));

    Rng tab_rng = { tg->seed ^ 0x517CC1B727220A95ULL };
    for (int g = 0; g < M; g++) {
        for (int j = 0; j < J; j++) {
            for (;;) {
                uint64_t a = 1 + rng_mod(&tab_rng, r - 1);
                uint64_t b = 1 + rng_mod(&tab_rng, r - 1);
                Point pt = ec_add_slow(ec_mul_slow(a, P, p, c), ec_mul_slow(b, Q, p, c), p, c);
                if (!pt.inf) {
                    int off = g * J + j;
                    jx[off] = pt.x; jy[off] = pt.y; ja[off] = a; jb_t[off] = b;
                    break;
                }
            }
        }
    }

    Rng start_rng = { tg->seed ^ 0xA5A5A5A55A5A5A5AULL };
    Rng esc_rng = { tg->seed ^ 0x123456789ABCDEF0ULL };
    Rng rand_esc_rng = { tg->seed ^ 0xFEDCBA9876543210ULL };

    uint64_t wx[W_MAX], wy[W_MAX], wa[W_MAX], wb[W_MAX];
    uint64_t h0[W_MAX], h1[W_MAX], h2[W_MAX], h3[W_MAX];
    bool pend_esc[W_MAX];
    uint64_t since_dp[W_MAX];
    uint64_t b1_pow[W_MAX], b1_lam[W_MAX], b1_x[W_MAX], b1_h1[W_MAX], b1_h2[W_MAX], b1_h3[W_MAX];
    bool b1_pe[W_MAX];

    #define RESET_BRENT(w) do { \
        b1_pow[w]=1; b1_lam[w]=0; b1_x[w]=wx[w]; b1_h1[w]=h1[w]; b1_h2[w]=h2[w]; b1_h3[w]=h3[w]; b1_pe[w]=pend_esc[w]; \
    } while (0)

    #define RESET_WALKER(w, rp) do { \
        spawn_w((rp), cv, P, Q, half_p, &wx[w], &wy[w], &wa[w], &wb[w]); \
        h0[w]=wx[w]; h1[w]=SENTINEL; h2[w]=SENTINEL; h3[w]=SENTINEL; \
        pend_esc[w]=false; since_dp[w]=0; \
        RESET_BRENT(w); \
    } while (0)

    for (int w = 0; w < W; w++) RESET_WALKER(w, &start_rng);

    DpMap dp_map;
    size_t init_cap = (DB <= 14) ? 2048 : (DB <= 16 ? 512 : 128);
    dpmap_init(&dp_map, init_cap);

    uint64_t adds = 0;
    int step_off[W_MAX];
    uint64_t dx[W_MAX], prod[W_MAX], nx[W_MAX], ny[W_MAX], na[W_MAX], nb[W_MAX];
    bool is_degen[W_MAX];
    const int nlanes = W / 8; /* 8 lanes for W=64, 2 lanes for W=16 */

    while (adds < max_adds) {
        for (int w = 0; w < W; w++) {
            uint32_t base = part_idx(wx[w], j_mask);
            uint32_t k;
            if (pend_esc[w]) {
                pend_esc[w] = false;
                res.escapes++;
                if (em == 2) {
                    k = (base + 1U) & j_mask;
                } else {
                    uint32_t delta = 1U + (uint32_t)(rng_next(&rand_esc_rng) % (uint64_t)(J - 1));
                    k = (base + delta) & j_mask;
                }
            } else {
                k = base;
            }
            int off = (w % M) * J + (int)k;
            step_off[w] = off;
            uint64_t d = sub_m(jx[off], wx[w], p);
            if (__builtin_expect(d == 0, 0)) { is_degen[w] = true; dx[w] = 1; }
            else { is_degen[w] = false; dx[w] = d; }
        }

        /* Multi-lane ILP Montgomery batch inversion (nlanes of 8 walkers) */
        for (int l = 0; l < nlanes; l++) {
            int b_idx = l * 8;
            prod[b_idx] = dx[b_idx];
            for (int i = 1; i < 8; i++) prod[b_idx + i] = mul_p(prod[b_idx + i - 1], dx[b_idx + i], p, c);
        }
        uint64_t lane_prod[8], lane_pref[8], lane_inv[8];
        for (int l = 0; l < nlanes; l++) lane_prod[l] = prod[l * 8 + 7];
        lane_pref[0] = lane_prod[0];
        for (int l = 1; l < nlanes; l++) lane_pref[l] = mul_p(lane_pref[l - 1], lane_prod[l], p, c);
        uint64_t inv_all = inv_mod(lane_pref[nlanes - 1], p);
        for (int l = nlanes - 1; l >= 1; l--) {
            lane_inv[l] = mul_p(inv_all, lane_pref[l - 1], p, c);
            inv_all = mul_p(inv_all, lane_prod[l], p, c);
        }
        lane_inv[0] = inv_all;

        for (int i = 7; i >= 0; i--) {
            for (int l = 0; l < nlanes; l++) {
                int w = l * 8 + i;
                uint64_t inv_dx;
                if (i > 0) {
                    inv_dx = mul_p(lane_inv[l], prod[w - 1], p, c);
                    lane_inv[l] = mul_p(lane_inv[l], dx[w], p, c);
                } else {
                    inv_dx = lane_inv[l];
                }
                int off = step_off[w];
                if (__builtin_expect(!is_degen[w], 1)) {
                    uint64_t dy = sub_m(jy[off], wy[w], p);
                    uint64_t lam = mul_p(dy, inv_dx, p, c);
                    uint64_t x3 = sub_m(sub_m(mul_p(lam, lam, p, c), wx[w], p), jx[off], p);
                    uint64_t y3 = sub_m(mul_p(lam, sub_m(wx[w], x3, p), p, c), wy[w], p);
                    uint64_t a3 = add_m(wa[w], ja[off], r);
                    uint64_t b3 = add_m(wb[w], jb_t[off], r);
                    fold_half(&y3, &a3, &b3, p, half_p, r);
                    nx[w] = x3; ny[w] = y3; na[w] = a3; nb[w] = b3;
                } else {
                    Point pt = ec_add_slow((Point){wx[w], wy[w], false}, (Point){jx[off], jy[off], false}, p, c);
                    if (pt.inf) { nx[w] = SENTINEL; }
                    else {
                        uint64_t a3 = add_m(wa[w], ja[off], r);
                        uint64_t b3 = add_m(wb[w], jb_t[off], r);
                        fold_half(&pt.y, &a3, &b3, p, half_p, r);
                        nx[w] = pt.x; ny[w] = pt.y; na[w] = a3; nb[w] = b3;
                    }
                }
            }
        }

        for (int w = 0; w < W; w++) {
            adds++;
            uint64_t xr = nx[w];
            if (__builtin_expect(xr == SENTINEL, 0)) {
                RESET_WALKER(w, &esc_rng);
                continue;
            }
            wx[w] = xr; wy[w] = ny[w]; wa[w] = na[w]; wb[w] = nb[w];
            since_dp[w]++;

            if (__builtin_expect((xr & dp_mask) == 0ULL, 0)) {
                res.dps++;
                since_dp[w] = 0;
                uint64_t a0 = 0, b0 = 0;
                if (dpmap_get_or_insert(&dp_map, xr, wa[w], wb[w], &a0, &b0)) {
                    if (b0 != wb[w]) {
                        uint64_t num = sub_m(wa[w], a0, r);
                        uint64_t den = sub_m(b0, wb[w], r);
                        res.k_rec = (uint64_t)(((__uint128_t)num * (__uint128_t)inv_mod(den, r)) % (__uint128_t)r);
                        res.adds = adds;
                        res.entries = dp_map.len;
                        res.solved = 1;
                        dpmap_free(&dp_map);
                        free(jx); free(jy); free(ja); free(jb_t);
                        return res;
                    }
                }
            }

            if (__builtin_expect(since_dp[w] >= cap_limit, 0)) {
                res.cap_restarts++;
                RESET_WALKER(w, &esc_rng);
                continue;
            }

            bool hit24 = (xr == h1[w]) | (xr == h2[w]) | (xr == h3[w]);
            h3[w] = h2[w]; h2[w] = h1[w]; h1[w] = h0[w]; h0[w] = xr;
            if (hit24) pend_esc[w] = true;

            /* Short-cycle Brent chase-breaker (cap 64: breaks algebraic period<=64 traps in BOTH em=1 and em=2 without killing O(sqrt(r)) rho self-loops) */
            b1_lam[w]++;
            if (__builtin_expect(xr == b1_x[w] && h1[w] == b1_h1[w] && h2[w] == b1_h2[w] && h3[w] == b1_h3[w] && pend_esc[w] == b1_pe[w], 0)) {
                res.brent_rescues++;
                RESET_WALKER(w, &esc_rng);
            } else if (b1_lam[w] == b1_pow[w]) {
                b1_x[w] = xr; b1_h1[w] = h1[w]; b1_h2[w] = h2[w]; b1_h3[w] = h3[w]; b1_pe[w] = pend_esc[w];
                if (b1_pow[w] < 64) b1_pow[w] <<= 1;
                b1_lam[w] = 0;
            }
        }
    }

    res.adds = adds;
    res.entries = dp_map.len;
    dpmap_free(&dp_map);
    free(jx); free(jy); free(ja); free(jb_t);
    return res;
}

static Curve g_curves[16];
static Target g_targets[1024];
static int g_tpc = 16;
static Job *g_jobs = NULL;
static RunRes *g_res = NULL;
static int g_njobs = 0;
static int g_next = 0;
static int g_done = 0;
static pthread_mutex_t g_mtx = PTHREAD_MUTEX_INITIALIZER;

static void *worker(void *arg) {
    (void)arg;
    for (;;) {
        pthread_mutex_lock(&g_mtx);
        int idx = g_next++;
        pthread_mutex_unlock(&g_mtx);
        if (idx >= g_njobs) break;
        Job jb = g_jobs[idx];
        g_res[idx] = run_one(&g_curves[jb.curve], &g_targets[jb.curve * g_tpc + jb.target], &jb);
        pthread_mutex_lock(&g_mtx);
        g_done++;
        int d = g_done;
        pthread_mutex_unlock(&g_mtx);
        if (d % 200 == 0 || d == g_njobs) {
            fprintf(stderr, "Progress: %d / %d solves complete\n", d, g_njobs);
            fflush(stderr);
        }
    }
    return NULL;
}

static void load_inputs(const char *path, int tpc) {
    g_tpc = tpc;
    FILE *f = fopen(path, "r");
    if (!f) { perror("fopen inputs"); exit(1); }
    char line[256];
    while (fgets(line, sizeof(line), f)) {
        if (line[0] == 'C') {
            Curve cv;
            sscanf(line, "C %d %llu %llu %llu %llu %llu %llu",
                   &cv.idx, &cv.p, &cv.c, &cv.b, &cv.r, &cv.px, &cv.py);
            g_curves[cv.idx] = cv;
        } else if (line[0] == 'T') {
            Target tg;
            sscanf(line, "T %d %d %llu %llu %llu",
                   &tg.curve, &tg.target, &tg.qx, &tg.qy, &tg.seed);
            g_targets[tg.curve * g_tpc + tg.target] = tg;
        }
    }
    fclose(f);
}

int main(int argc, char **argv) {
    if (argc < 5) {
        fprintf(stderr, "Usage: %s <inputs.txt> <mode:calib|calib480|full> <threads> <out.tsv>\n", argv[0]);
        return 2;
    }
    const char *mode_s = argv[2];
    int tpc = (strcmp(mode_s, "calib480") == 0) ? 48 : 16;
    load_inputs(argv[1], tpc);
    int nthreads = atoi(argv[3]);

    typedef struct { int W, J, m, DB, em; } CellSpec;
    CellSpec specs[40];
    int ncells = 0;

    if (strcmp(mode_s, "calib") == 0) {
        /* 12 deterministic calibration cells: W=64, J=256, m in {1,4,16,64}, DB in {14,16,18} */
        int ms[4] = {1, 4, 16, 64};
        int dbs[3] = {14, 16, 18};
        for (int mi = 0; mi < 4; mi++)
            for (int di = 0; di < 3; di++)
                specs[ncells++] = (CellSpec){64, 256, ms[mi], dbs[di], 2};
    } else if (strcmp(mode_s, "calib480") == 0) {
        int ms[2] = {64, 16};
        int dbs[3] = {18, 16, 14};
        for (int mi = 0; mi < 2; mi++)
            for (int di = 0; di < 3; di++)
                specs[ncells++] = (CellSpec){64, 256, ms[mi], dbs[di], 2};
    } else if (strcmp(mode_s, "det_new") == 0) {
        /* 8 new deterministic cells: DB=20 at m in {64,16,4,1} + W=16 m=16 DB16/18 + J=64 m=16 DB16/18 */
        int ms[4] = {64, 16, 4, 1};
        for (int mi = 0; mi < 4; mi++) specs[ncells++] = (CellSpec){64, 256, ms[mi], 20, 2};
        specs[ncells++] = (CellSpec){64, 64, 16, 18, 2};
        specs[ncells++] = (CellSpec){64, 64, 16, 16, 2};
        specs[ncells++] = (CellSpec){16, 256, 16, 18, 2};
        specs[ncells++] = (CellSpec){16, 256, 16, 16, 2};
    } else if (strcmp(mode_s, "rand_all") == 0) {
        /* 13 random cells: controls J=64 & W=16 (4) + primary m in {16,4,1} DB in {18,16,14} (9) */
        specs[ncells++] = (CellSpec){64, 64, 16, 18, 1};
        specs[ncells++] = (CellSpec){64, 64, 16, 16, 1};
        specs[ncells++] = (CellSpec){16, 256, 16, 18, 1};
        specs[ncells++] = (CellSpec){16, 256, 16, 16, 1};
        int pms[3] = {16, 4, 1};
        int pdbs[3] = {18, 16, 14};
        for (int mi = 0; mi < 3; mi++)
            for (int di = 0; di < 3; di++)
                specs[ncells++] = (CellSpec){64, 256, pms[mi], pdbs[di], 1};
    } else if (strcmp(mode_s, "full") == 0) {
        /* Put heaviest random cells FIRST for LPT thread balance */
        /* Controls: J=64 m=16 DB16/18 both (4), W=16 m=16 DB16/18 both (4) */
        specs[ncells++] = (CellSpec){64, 64, 16, 18, 1};
        specs[ncells++] = (CellSpec){64, 64, 16, 16, 1};
        specs[ncells++] = (CellSpec){16, 256, 16, 18, 1};
        specs[ncells++] = (CellSpec){16, 256, 16, 16, 1};
        /* Primary random: W=64 J=256 m in {16,4,1} DB in {18,16,14} (9) */
        int pms[3] = {16, 4, 1};
        int pdbs[3] = {18, 16, 14};
        for (int mi = 0; mi < 3; mi++)
            for (int di = 0; di < 3; di++)
                specs[ncells++] = (CellSpec){64, 256, pms[mi], pdbs[di], 1};
        /* Deterministic: primary m in {1,4,16} DB in {14,16,18,20} (12) + m=64 DB in {14,16,18,20} (4) + controls det (4) */
        int dms[4] = {64, 16, 4, 1};
        int ddbs[4] = {20, 18, 16, 14};
        for (int mi = 0; mi < 4; mi++)
            for (int di = 0; di < 4; di++)
                specs[ncells++] = (CellSpec){64, 256, dms[mi], ddbs[di], 2};
        specs[ncells++] = (CellSpec){64, 64, 16, 18, 2};
        specs[ncells++] = (CellSpec){64, 64, 16, 16, 2};
        specs[ncells++] = (CellSpec){16, 256, 16, 18, 2};
        specs[ncells++] = (CellSpec){16, 256, 16, 16, 2};
    } else {
        fprintf(stderr, "Unknown mode: %s\n", mode_s);
        return 2;
    }

    g_njobs = ncells * 10 * tpc;
    g_jobs = (Job *)malloc((size_t)g_njobs * sizeof(Job));
    int k = 0;
    for (int cid = 0; cid < ncells; cid++) {
        for (int ci = 0; ci < 10; ci++) {
            for (int ti = 0; ti < tpc; ti++) {
                g_jobs[k++] = (Job){cid, ci, ti, specs[cid].W, specs[cid].J, specs[cid].m, specs[cid].DB, specs[cid].em};
            }
        }
    }
    g_res = (RunRes *)calloc((size_t)g_njobs, sizeof(RunRes));

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    pthread_t *ths = (pthread_t *)malloc((size_t)nthreads * sizeof(pthread_t));
    for (int i = 0; i < nthreads; i++) pthread_create(&ths[i], NULL, worker, NULL);
    for (int i = 0; i < nthreads; i++) pthread_join(ths[i], NULL);
    free(ths);
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dt = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);

    uint64_t tot_adds = 0, tot_solved = 0;
    for (int i = 0; i < g_njobs; i++) { tot_adds += g_res[i].adds; tot_solved += (uint64_t)g_res[i].solved; }
    fprintf(stderr, "Finished %d solves (%llu solved) in %.2f s: %.3f B adds (%.2f M adds/s)\n",
            g_njobs, (unsigned long long)tot_solved, dt, tot_adds / 1e9, tot_adds / dt / 1e6);

    FILE *fo = fopen(argv[4], "w");
    if (!fo) { perror("fopen out"); return 1; }
    fprintf(fo, "curve\ttarget\tW\tJ\tm\tDB\tem\tadds\tdps\tentries\tescapes\tcap_restarts\tbrent_rescues\tk_rec\tsolved\n");
    for (int i = 0; i < g_njobs; i++) {
        Job *jb = &g_jobs[i];
        RunRes *rs = &g_res[i];
        fprintf(fo, "%d\t%d\t%d\t%d\t%d\t%d\t%d\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%d\n",
                jb->curve, jb->target, jb->W, jb->J, jb->m, jb->DB, jb->em,
                (unsigned long long)rs->adds, (unsigned long long)rs->dps, (unsigned long long)rs->entries,
                (unsigned long long)rs->escapes, (unsigned long long)rs->cap_restarts,
                (unsigned long long)rs->brent_rescues, (unsigned long long)rs->k_rec, rs->solved);
    }
    fclose(fo);
    free(g_jobs); free(g_res);
    return 0;
}
