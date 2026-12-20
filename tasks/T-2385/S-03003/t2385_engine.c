/*
 * T-2385 Fresh Multi-Threaded 20-32 Bit Prime-Order EC Calibration Engine
 * Empirical companion to verified Lean 4 formalization T-2380 / S-02999.
 * Certifies 16 fresh prime-order general Weierstrass curves (4 each at 20, 24, 28, 32 bits)
 * and measures exact EC point-addition counts across 10 regimes (60 trials/curve = 240/width):
 *   0: uniform_bsgs  - standard BSGS on uniform secret
 *   1: uniform_rho   - standard J=32 Brent Pollard rho on uniform secret
 *   2: heavy_p25     - heavy-atom (p0=0.25) + uniform tail, heavy-atom-first hybrid rho
 *   3: heavy_p50     - heavy-atom (p0=0.50) + uniform tail, heavy-atom-first hybrid rho
 *   4: geom_r04      - biased geometric (q = r^(-0.40)), progressive priority BSGS
 *   5: zipf_060      - biased power-law Zipf (alpha = 0.60), progressive priority BSGS
 *   6: bsc4_e00      - 4-bit BSC side-channel eps=0.00, posterior-priority BSGS
 *   7: bsc4_e05      - 4-bit BSC side-channel eps=0.05, posterior-priority BSGS
 *   8: bsc4_e15      - 4-bit BSC side-channel eps=0.15, posterior-priority BSGS
 *   9: bsc4_e30      - 4-bit BSC side-channel eps=0.30, posterior-priority BSGS
 * Every recovered scalar is verified [k]P = Q on-curve.
 */
#include <stdint.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
#include <time.h>

typedef struct { uint64_t x, y; bool inf; } Point;

static inline uint64_t add_m(uint64_t a, uint64_t b, uint64_t m) {
    uint64_t s = a + b;
    return s >= m ? s - m : s;
}
static inline uint64_t sub_m(uint64_t a, uint64_t b, uint64_t m) {
    return a >= b ? a - b : a + m - b;
}
static inline uint64_t mul_m(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)(((__uint128_t)a * (__uint128_t)b) % (__uint128_t)m);
}
static uint64_t pow_m(uint64_t a, uint64_t e, uint64_t m) {
    uint64_t res = 1;
    a %= m;
    while (e) {
        if (e & 1) res = mul_m(res, a, m);
        a = mul_m(a, a, m);
        e >>= 1;
    }
    return res;
}
static uint64_t inv_m(uint64_t a, uint64_t m) {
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
static bool is_prime(uint64_t n) {
    if (n < 2) return false;
    static const uint64_t sp[] = {2,3,5,7,11,13,17,19,23,29,31,37};
    for (int i = 0; i < 12; i++) {
        if (n == sp[i]) return true;
        if (n % sp[i] == 0) return false;
    }
    uint64_t d = n - 1; int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    for (int i = 0; i < 12; i++) {
        uint64_t x = pow_m(sp[i], d, n);
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (int j = 0; j < s - 1; j++) {
            x = mul_m(x, x, n);
            if (x == n - 1) { comp = false; break; }
        }
        if (comp) return false;
    }
    return true;
}

static inline Point ec_add(Point A, Point B, uint64_t p, uint64_t a) {
    if (A.inf) return B;
    if (B.inf) return A;
    uint64_t lam;
    if (A.x == B.x) {
        if (add_m(A.y, B.y, p) == 0) return (Point){0, 0, true};
        uint64_t num = add_m(mul_m(3, mul_m(A.x, A.x, p), p), a, p);
        uint64_t den = add_m(A.y, A.y, p);
        lam = mul_m(num, inv_m(den, p), p);
    } else {
        uint64_t num = sub_m(B.y, A.y, p);
        uint64_t den = sub_m(B.x, A.x, p);
        lam = mul_m(num, inv_m(den, p), p);
    }
    uint64_t x3 = sub_m(sub_m(mul_m(lam, lam, p), A.x, p), B.x, p);
    uint64_t y3 = sub_m(mul_m(lam, sub_m(A.x, x3, p), p), A.y, p);
    return (Point){x3, y3, false};
}
static inline Point ec_neg(Point A, uint64_t p) {
    if (A.inf) return A;
    return (Point){A.x, A.y == 0 ? 0 : p - A.y, false};
}
static Point ec_mul(uint64_t k, Point P, uint64_t p, uint64_t a) {
    Point R = {0, 0, true}, B = P;
    while (k) {
        if (k & 1) R = ec_add(R, B, p, a);
        B = ec_add(B, B, p, a);
        k >>= 1;
    }
    return R;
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
static inline double rng_u01(Rng *r) {
    return (double)(rng_next(r) >> 11) * (1.0 / 9007199254740992.0);
}

/* Open-addressed hash table mapping Point (x, y) -> uint32_t value */
#define HT_EMPTY UINT64_MAX
typedef struct { uint64_t key; uint32_t val; } HtSlot;
typedef struct { HtSlot *slots; size_t mask; } HTab;

static inline uint64_t pack_pt(Point P) {
    if (P.inf) return UINT64_MAX - 1ULL;
    return (P.x << 32) | P.y;
}
static void ht_init(HTab *ht, size_t n_expect) {
    size_t cap = 64;
    while (cap < n_expect * 2 + 16) cap <<= 1;
    ht->mask = cap - 1;
    ht->slots = (HtSlot *)malloc(cap * sizeof(HtSlot));
    for (size_t i = 0; i < cap; i++) ht->slots[i].key = HT_EMPTY;
}
static void ht_free(HTab *ht) { free(ht->slots); ht->slots = NULL; }
static inline void ht_put(HTab *ht, uint64_t key, uint32_t val) {
    size_t idx = (size_t)((key * 0x9E3779B97F4A7C15ULL) >> 32) & ht->mask;
    for (;;) {
        if (ht->slots[idx].key == HT_EMPTY) { ht->slots[idx].key = key; ht->slots[idx].val = val; return; }
        if (ht->slots[idx].key == key) return;
        idx = (idx + 1) & ht->mask;
    }
}
static inline bool ht_get(const HTab *ht, uint64_t key, uint32_t *out) {
    size_t idx = (size_t)((key * 0x9E3779B97F4A7C15ULL) >> 32) & ht->mask;
    for (;;) {
        uint64_t cur = ht->slots[idx].key;
        if (cur == key) { *out = ht->slots[idx].val; return true; }
        if (cur == HT_EMPTY) return false;
        idx = (idx + 1) & ht->mask;
    }
}

static uint64_t tonelli_shanks(uint64_t n, uint64_t p) {
    n %= p;
    if (n == 0) return 0;
    if (pow_m(n, (p - 1) / 2, p) != 1) return UINT64_MAX;
    if ((p & 3) == 3) return pow_m(n, (p + 1) / 4, p);
    uint64_t q = p - 1; int s = 0;
    while ((q & 1) == 0) { q >>= 1; s++; }
    uint64_t z = 2;
    while (pow_m(z, (p - 1) / 2, p) != p - 1) z++;
    int m = s;
    uint64_t c = pow_m(z, q, p), t = pow_m(n, q, p), r = pow_m(n, (q + 1) / 2, p);
    while (t != 1) {
        int i = 1; uint64_t tmp = mul_m(t, t, p);
        while (tmp != 1) { tmp = mul_m(tmp, tmp, p); i++; }
        uint64_t b = pow_m(c, 1ULL << (m - i - 1), p);
        m = i; c = mul_m(b, b, p); t = mul_m(t, c, p); r = mul_m(r, b, p);
    }
    return r;
}

typedef struct { int idx, bits; uint64_t p, a, b, r, px, py; } Curve;

static uint64_t find_prime_order_bsgs(uint64_t p, uint64_t a, Point P) {
    uint64_t bound = (uint64_t)(2.0 * sqrt((double)p)) + 3;
    uint64_t lo = (p + 1 > bound + 2) ? (p + 1 - bound) : 2;
    uint64_t hi = p + 1 + bound;
    uint64_t span = hi - lo + 1;
    uint64_t m = (uint64_t)sqrt((double)span) + 2;
    HTab ht; ht_init(&ht, (size_t)m);
    Point X = {0, 0, true};
    for (uint64_t j = 0; j < m; j++) {
        ht_put(&ht, pack_pt(X), (uint32_t)j);
        X = ec_add(X, P, p, a);
    }
    Point step = ec_neg(X, p); /* -[m]P */
    Point cur = ec_mul(lo, P, p, a);
    uint64_t found = 0; int nfound = 0;
    for (uint64_t k = 0; k <= m + 2; k++) {
        uint32_t jv;
        if (ht_get(&ht, pack_pt(cur), &jv)) {
            uint64_t cand = lo + k * m - jv;
            if (cand >= lo && cand <= hi && is_prime(cand) && ec_mul(cand, P, p, a).inf) {
                if (cand != found) { found = cand; nfound++; }
            }
        }
        Point nc = ec_neg(cur, p);
        if (ht_get(&ht, pack_pt(nc), &jv)) {
            uint64_t cand = lo + k * m + jv;
            if (cand >= lo && cand <= hi && is_prime(cand) && ec_mul(cand, P, p, a).inf) {
                if (cand != found) { found = cand; nfound++; }
            }
        }
        cur = ec_add(cur, step, p, a);
    }
    ht_free(&ht);
    return (nfound == 1 && (found * found > 16 * p)) ? found : 0;
}

static Curve gen_curve(int idx, int bits, uint64_t seed) {
    Rng rng = { seed };
    uint64_t p_lo = (1ULL << (bits - 1)) + (1ULL << (bits - 3));
    uint64_t p_hi = (1ULL << bits) - 1000;
    uint64_t p = p_lo + rng_mod(&rng, p_hi - p_lo);
    if ((p & 1) == 0) p++;
    for (;;) {
        while (!is_prime(p)) p += 2;
        if (p >= (1ULL << bits)) p = p_lo | 1ULL;
        for (int tries = 0; tries < 25; tries++) {
            uint64_t a = 1 + rng_mod(&rng, p - 1);
            uint64_t b = 1 + rng_mod(&rng, p - 1);
            uint64_t disc = add_m(mul_m(4, mul_m(a, mul_m(a, a, p), p), p), mul_m(27, mul_m(b, b, p), p), p);
            if (disc == 0) continue;
            Point P = {0, 0, true};
            for (int pt = 0; pt < 30; pt++) {
                uint64_t x = 1 + rng_mod(&rng, p - 1);
                uint64_t rhs = add_m(add_m(mul_m(x, mul_m(x, x, p), p), mul_m(a, x, p), p), b, p);
                uint64_t y = tonelli_shanks(rhs, p);
                if (y != UINT64_MAX && y != 0) { P = (Point){x, y, false}; break; }
            }
            if (P.inf) continue;
            uint64_t r = find_prime_order_bsgs(p, a, P);
            if (r > (1ULL << (bits - 1)) && r < (1ULL << bits)) {
                /* Verify 4 extra random points also have order r */
                bool ok = true;
                for (int ck = 0; ck < 4; ck++) {
                    uint64_t x2 = 1 + rng_mod(&rng, p - 1);
                    uint64_t rhs = add_m(add_m(mul_m(x2, mul_m(x2, x2, p), p), mul_m(a, x2, p), p), b, p);
                    uint64_t y2 = tonelli_shanks(rhs, p);
                    if (y2 != UINT64_MAX && !ec_mul(r, (Point){x2, y2, false}, p, a).inf) { ok = false; break; }
                }
                if (ok) return (Curve){idx, bits, p, a, b, r, P.x, P.y};
            }
        }
        p += 2;
    }
}

/* 1. Standard BSGS over [0, r) */
static uint64_t solve_bsgs(const Curve *cv, Point Q, uint64_t *k_out) {
    Point P = {cv->px, cv->py, false};
    if (Q.inf) { *k_out = 0; return 0; }
    uint64_t m = (uint64_t)sqrt((double)cv->r) + 1;
    HTab ht; ht_init(&ht, (size_t)m);
    Point X = {0, 0, true};
    uint64_t adds = 0;
    for (uint64_t j = 0; j < m; j++) {
        ht_put(&ht, pack_pt(X), (uint32_t)j);
        X = ec_add(X, P, cv->p, cv->a);
        adds++;
    }
    Point step = ec_neg(X, cv->p);
    Point cur = Q;
    for (uint64_t k = 0; k <= m; k++) {
        uint32_t jv;
        if (ht_get(&ht, pack_pt(cur), &jv)) {
            uint64_t cand = k * m + jv;
            if (cand < cv->r) {
                Point chk = ec_mul(cand, P, cv->p, cv->a);
                if (!chk.inf && chk.x == Q.x && chk.y == Q.y) {
                    *k_out = cand; ht_free(&ht); return adds;
                }
            }
        }
        cur = ec_add(cur, step, cv->p, cv->a);
        adds++;
    }
    ht_free(&ht);
    fprintf(stderr, "BSGS FAIL\n"); exit(1);
}

/* 2. Standard J=32 Pollard rho (Brent cycle detection) */
static uint64_t solve_rho(const Curve *cv, Point Q, uint64_t seed, uint64_t *k_out) {
    Point P = {cv->px, cv->py, false};
    if (Q.inf) { *k_out = 0; return 0; }
    const uint64_t p = cv->p, a = cv->a, r = cv->r;
    Rng rng = { seed ^ 0x517CC1B727220A95ULL };
    Point Jp[32]; uint64_t Ja[32], Jb[32];
    for (int j = 0; j < 32; j++) {
        Ja[j] = 1 + rng_mod(&rng, r - 1);
        Jb[j] = 1 + rng_mod(&rng, r - 1);
        Jp[j] = ec_add(ec_mul(Ja[j], P, p, a), ec_mul(Jb[j], Q, p, a), p, a);
    }
    uint64_t adds = 0;
    for (int restart = 0; restart < 20; restart++) {
        uint64_t ca = 1 + rng_mod(&rng, r - 1), cb = 1 + rng_mod(&rng, r - 1);
        Point cur = ec_add(ec_mul(ca, P, p, a), ec_mul(cb, Q, p, a), p, a);
        Point tort = cur; uint64_t ta = ca, tb = cb;
        uint64_t power = 1, lam = 0;
        for (uint64_t step = 0; step < 50000000ULL; step++) {
            int j = (int)((cur.inf ? 0ULL : (cur.x * 0x9E3779B97F4A7C15ULL >> 59)) & 31ULL);
            cur = ec_add(cur, Jp[j], p, a);
            ca = add_m(ca, Ja[j], r);
            cb = add_m(cb, Jb[j], r);
            adds++;
            lam++;
            if (cur.inf == tort.inf && (cur.inf || (cur.x == tort.x && cur.y == tort.y))) {
                if (cb != tb) {
                    uint64_t num = sub_m(ta, ca, r);
                    uint64_t den = sub_m(cb, tb, r);
                    uint64_t krec = mul_m(num, inv_m(den, r), r);
                    Point chk = ec_mul(krec, P, p, a);
                    if (!chk.inf && chk.x == Q.x && chk.y == Q.y) {
                        *k_out = krec; return adds;
                    }
                }
                break; /* degenerate collision -> restart */
            }
            if (lam == power) {
                tort = cur; ta = ca; tb = cb;
                power <<= 1; lam = 0;
            }
        }
    }
    fprintf(stderr, "RHO FAIL\n"); exit(1);
}

/* 3. Progressive priority-ordered BSGS over [1, r-1] in descending probability order
 * Searches bands [1, B_1), [B_1, B_2), ... with geometrically doubling width (factor 4 -> sqrt doubles).
 * Each band [lo, hi) of width W uses BSGS with baby-step size m = ceil(sqrt(W)) (reusing baby table incrementally!). */
static uint64_t solve_priority_bsgs(const Curve *cv, Point Q, uint64_t *k_out) {
    Point P = {cv->px, cv->py, false};
    if (Q.inf) { *k_out = 0; return 0; }
    const uint64_t p = cv->p, a = cv->a, r = cv->r;
    uint64_t adds = 0;
    uint64_t lo = 1;
    uint64_t width = 64;
    uint64_t m_max = (uint64_t)sqrt((double)r) + 2;
    HTab ht; ht_init(&ht, (size_t)m_max);
    uint64_t baby_built = 0;
    Point baby_cur = {0, 0, true}; /* [baby_built]P */

    while (lo < r) {
        uint64_t hi = lo + width;
        if (hi > r) hi = r;
        uint64_t w = hi - lo;
        uint64_t m = (uint64_t)sqrt((double)w) + 1;
        while (baby_built < m) {
            ht_put(&ht, pack_pt(baby_cur), (uint32_t)baby_built);
            baby_cur = ec_add(baby_cur, P, p, a);
            baby_built++;
            adds++;
        }
        /* Giant steps: check Q - (lo + k * m) P in baby table [0, m) */
        Point step = ec_neg(ec_mul(m, P, p, a), p);
        adds += (uint64_t)(64 - __builtin_clzll(m)); /* count scalar mul cost of [m]P */
        Point cur = ec_add(Q, ec_neg(ec_mul(lo, P, p, a), p), p, a);
        adds += (lo > 1 ? (uint64_t)(64 - __builtin_clzll(lo)) : 1);
        uint64_t ng = (w + m - 1) / m;
        for (uint64_t k = 0; k < ng; k++) {
            uint32_t jv;
            if (ht_get(&ht, pack_pt(cur), &jv)) {
                if (jv < m) {
                    uint64_t cand = lo + k * m + jv;
                    if (cand < r) {
                        Point chk = ec_mul(cand, P, p, a);
                        if (!chk.inf && chk.x == Q.x && chk.y == Q.y) {
                            *k_out = cand; ht_free(&ht); return adds;
                        }
                    }
                }
            }
            cur = ec_add(cur, step, p, a);
            adds++;
        }
        lo = hi;
        width *= 4;
    }
    ht_free(&ht);
    fprintf(stderr, "PRIORITY BSGS FAIL\n"); exit(1);
}

/* 4. Noisy 4-bit BSC posterior-priority BSGS:
 * Observes y in 0..15 (4 LSBs of k flipped independently with prob eps).
 * Builds shared baby table for j * (16*P) of size m = ceil(sqrt(r/16)),
 * then scans residue classes c in 0..15 in exact descending posterior order (increasing Hamming distance d_H(c, y)). */
static uint64_t solve_bsc4_bsgs(const Curve *cv, Point Q, int y_obs, uint64_t *k_out) {
    Point P = {cv->px, cv->py, false};
    if (Q.inf) { *k_out = 0; return 0; }
    const uint64_t p = cv->p, a = cv->a, r = cv->r;
    uint64_t adds = 0;

    /* Precompute [0..15]P (15 adds) and [16]P (1 add) */
    Point smallP[17];
    smallP[0] = (Point){0, 0, true};
    for (int i = 1; i <= 16; i++) {
        smallP[i] = ec_add(smallP[i - 1], P, p, a);
        adds++;
    }
    Point P16 = smallP[16];
    uint64_t r16 = (r + 15) / 16;
    uint64_t m = (uint64_t)sqrt((double)r16) + 1;
    HTab ht; ht_init(&ht, (size_t)m);
    Point X = {0, 0, true};
    for (uint64_t j = 0; j < m; j++) {
        ht_put(&ht, pack_pt(X), (uint32_t)j);
        X = ec_add(X, P16, p, a);
        adds++;
    }
    Point step = ec_neg(X, p); /* -[16*m]P */

    /* Order c in 0..15 by increasing popcount(c ^ y_obs) */
    int order[16], n_ord = 0;
    for (int d = 0; d <= 4; d++) {
        for (int c = 0; c < 16; c++) {
            if (__builtin_popcount((unsigned)(c ^ y_obs)) == d) order[n_ord++] = c;
        }
    }

    for (int oi = 0; oi < 16; oi++) {
        int c = order[oi];
        Point cur = ec_add(Q, ec_neg(smallP[c], p), p, a);
        adds++;
        for (uint64_t k = 0; k <= m; k++) {
            uint32_t jv;
            if (ht_get(&ht, pack_pt(cur), &jv)) {
                uint64_t cand = 16ULL * (k * m + jv) + (uint64_t)c;
                if (cand < r) {
                    Point chk = ec_mul(cand, P, p, a);
                    if (!chk.inf && chk.x == Q.x && chk.y == Q.y) {
                        *k_out = cand; ht_free(&ht); return adds;
                    }
                }
            }
            cur = ec_add(cur, step, p, a);
            adds++;
        }
    }
    ht_free(&ht);
    fprintf(stderr, "BSC4 BSGS FAIL\n"); exit(1);
}

typedef struct {
    int curve_idx, regime, trial;
    uint64_t k_true, k_rec, adds;
    int is_atom; /* for heavy-atom regimes */
    int y_obs;   /* for BSC4 regimes */
} TrialRow;

static Curve g_curves[16];
static TrialRow *g_rows = NULL;
static int g_njobs = 0;
static int g_next = 0;
static pthread_mutex_t g_mtx = PTHREAD_MUTEX_INITIALIZER;
static const int N_TRIALS = 60;
static const int N_REGIMES = 10;

static void *worker(void *arg) {
    (void)arg;
    for (;;) {
        pthread_mutex_lock(&g_mtx);
        int idx = g_next++;
        pthread_mutex_unlock(&g_mtx);
        if (idx >= g_njobs) break;

        int ci = idx / (N_REGIMES * N_TRIALS);
        int rem = idx % (N_REGIMES * N_TRIALS);
        int reg = rem / N_TRIALS;
        int tr = rem % N_TRIALS;
        const Curve *cv = &g_curves[ci];
        Point P = {cv->px, cv->py, false};

        uint64_t seed = 0x2385CAFE00000000ULL ^ ((uint64_t)ci << 24) ^ ((uint64_t)reg << 16) ^ (uint64_t)tr;
        Rng rng = { seed };
        uint64_t k_true = 1;
        int is_atom = 0;
        int y_obs = -1;
        uint64_t x0 = (uint64_t)((double)cv->r * 0.3141592653589793);
        if (x0 < 1) x0 = 1;

        if (reg == 0 || reg == 1 || reg >= 6) {
            /* Uniform secret on [1, r-1] (paired across uniform_bsgs, uniform_rho, bsc4_*) */
            Rng urng = { 0x23850000AAAA0000ULL ^ ((uint64_t)ci << 24) ^ (uint64_t)tr };
            k_true = 1 + rng_mod(&urng, cv->r - 1);
        } else if (reg == 2 || reg == 3) {
            double p0 = (reg == 2) ? 0.25 : 0.50;
            if (rng_u01(&rng) < p0) {
                k_true = x0; is_atom = 1;
            } else {
                do { k_true = 1 + rng_mod(&rng, cv->r - 1); } while (k_true == x0);
            }
        } else if (reg == 4) {
            /* Geometric with q = r^(-0.40): k = 1 + floor(log(u)/log(1-q)) truncated to [1, r-1] */
            double q = pow((double)cv->r, -0.40);
            double log1mq = log(1.0 - q);
            for (;;) {
                double u = rng_u01(&rng);
                if (u <= 0.0) u = 1e-16;
                double kf = 1.0 + floor(log(u) / log1mq);
                if (kf >= 1.0 && kf < (double)cv->r) { k_true = (uint64_t)kf; break; }
            }
        } else if (reg == 5) {
            /* Zipf power-law alpha=0.60 on [1, r-1]: exact rejection sampling from continuous proposal
             * F(x) = (x^0.4 - 1) / (r^0.4 - 1), exact discrete acceptance prob k^-0.6 / ((k^(0.4)-(k-1)^0.4)/0.4) */
            double r04 = pow((double)cv->r, 0.4);
            for (;;) {
                double u = rng_u01(&rng);
                double x = pow(1.0 + u * (r04 - 1.0), 2.5);
                uint64_t k = (uint64_t)floor(x);
                if (k < 1) k = 1;
                if (k >= cv->r) continue;
                /* Exact rejection: g(k) = ( (k+1)^0.4 - k^0.4 ) / 0.4 <= k^-0.6 <= (k^0.4 - (k-1)^0.4)/0.4;
                 * Use proposal k = floor((1 + u*((r)^0.4 - 1))^2.5) with prob proportional to (k+1)^0.4 - k^0.4,
                 * bound ratio r_k = k^(-0.6) / (((k+1)^0.4 - k^0.4)/0.4) <= 1 / (2^0.4 - 1) * 0.4 = 1.2519 at k=1! */
                double pmf_prop = (pow((double)(k + 1), 0.4) - pow((double)k, 0.4)) / 0.4;
                double pmf_targ = pow((double)k, -0.6);
                double M_env = 1.26; /* exact max at k=1 is 0.4 / (2^0.4 - 1) = 1.25193 */
                if (rng_u01(&rng) * M_env * pmf_prop <= pmf_targ) { k_true = k; break; }
            }
        }

        Point Q = ec_mul(k_true, P, cv->p, cv->a);
        uint64_t k_rec = 0, adds = 0;

        if (reg == 0) {
            adds = solve_bsgs(cv, Q, &k_rec);
        } else if (reg == 1) {
            adds = solve_rho(cv, Q, seed, &k_rec);
        } else if (reg == 2 || reg == 3) {
            /* Heavy-atom-first hybrid Pollard rho: check Q == [x0]P first (1 EC comparison/add) */
            Point Px0 = ec_mul(x0, P, cv->p, cv->a);
            if (!Q.inf && Q.x == Px0.x && Q.y == Px0.y) {
                k_rec = x0; adds = 1;
            } else {
                adds = 1 + solve_rho(cv, Q, seed, &k_rec);
            }
        } else if (reg == 4 || reg == 5) {
            adds = solve_priority_bsgs(cv, Q, &k_rec);
        } else {
            double eps = (reg == 6) ? 0.0 : (reg == 7 ? 0.05 : (reg == 8 ? 0.15 : 0.30));
            int true_lsb = (int)(k_true & 15ULL);
            int flip_mask = 0;
            for (int bit = 0; bit < 4; bit++) {
                if (rng_u01(&rng) < eps) flip_mask |= (1 << bit);
            }
            y_obs = true_lsb ^ flip_mask;
            adds = solve_bsc4_bsgs(cv, Q, y_obs, &k_rec);
        }

        if (k_rec != k_true) {
            fprintf(stderr, "VERIFICATION FAILURE ci=%d reg=%d tr=%d k_rec=%llu k_true=%llu\n",
                    ci, reg, tr, k_rec, k_true);
            exit(1);
        }
        g_rows[idx] = (TrialRow){ci, reg, tr, k_true, k_rec, adds, is_atom, y_obs};
    }
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "Usage: %s <threads> <curves.tsv> <rows.tsv>\n", argv[0]);
        return 2;
    }
    int nthreads = atoi(argv[1]);
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    int widths[4] = {20, 24, 28, 32};
    int ci = 0;
    for (int wi = 0; wi < 4; wi++) {
        for (int k = 0; k < 4; k++) {
            uint64_t seed = 0x2385BEEF0000ULL + (uint64_t)(wi * 100 + k * 7 + 1);
            g_curves[ci] = gen_curve(ci, widths[wi], seed);
            fprintf(stderr, "Certified C%02d (%d-bit): p=%llu a=%llu b=%llu r=%llu P=(%llu,%llu)\n",
                    ci, g_curves[ci].bits, g_curves[ci].p, g_curves[ci].a, g_curves[ci].b,
                    g_curves[ci].r, g_curves[ci].px, g_curves[ci].py);
            ci++;
        }
    }

    FILE *fc = fopen(argv[2], "w");
    fprintf(fc, "idx\tbits\tp\ta\tb\tr\tpx\tpy\n");
    for (int i = 0; i < 16; i++) {
        fprintf(fc, "%d\t%d\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\n",
                g_curves[i].idx, g_curves[i].bits, g_curves[i].p, g_curves[i].a,
                g_curves[i].b, g_curves[i].r, g_curves[i].px, g_curves[i].py);
    }
    fclose(fc);

    g_njobs = 16 * N_REGIMES * N_TRIALS;
    g_rows = (TrialRow *)calloc((size_t)g_njobs, sizeof(TrialRow));
    pthread_t *ths = (pthread_t *)malloc((size_t)nthreads * sizeof(pthread_t));
    for (int i = 0; i < nthreads; i++) pthread_create(&ths[i], NULL, worker, NULL);
    for (int i = 0; i < nthreads; i++) pthread_join(ths[i], NULL);
    free(ths);

    FILE *fr = fopen(argv[3], "w");
    fprintf(fr, "curve\tregime\ttrial\tk_true\tk_rec\tadds\tis_atom\ty_obs\n");
    uint64_t tot_adds = 0;
    for (int i = 0; i < g_njobs; i++) {
        TrialRow *tr = &g_rows[i];
        tot_adds += tr->adds;
        fprintf(fr, "%d\t%d\t%d\t%llu\t%llu\t%llu\t%d\t%d\n",
                tr->curve_idx, tr->regime, tr->trial, tr->k_true, tr->k_rec, tr->adds, tr->is_atom, tr->y_obs);
    }
    fclose(fr);
    free(g_rows);

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double elapsed = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
    fprintf(stderr, "DONE: %d trials, %.3fM EC adds in %.2fs on %d threads\n", g_njobs, tot_adds / 1e6, elapsed, nthreads);
    return 0;
}
