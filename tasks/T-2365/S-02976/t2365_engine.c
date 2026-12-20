/*
 * T-2365 Fresh Multi-Threaded C Engine
 * Compares:
 *   MODE 1 (fullstate_lag68): Full 4th-order Markov state S_t = (x_t, x_{t-1}, x_{t-2}, x_{t-3}, pend_esc_t)
 *                             lag-6/8 ring-buffer respawn (12 u64 registers + 12-bit pe_hist bitmask),
 *                             with passive 3-tier Brent observer for uncaught traps & dead-adds telemetry.
 *   MODE 2 (brent_3tier):     Active 3-tier Brent full-state cycle rescue on identical state S_t.
 *
 * Walk: A=2 negation walk (canonical even y), J=256, W=32, lag-2..4 deterministic +1 escape,
 *       cap_limit = 40 << DB, no useless-DP respawn in either arm.
 */
#include <stdint.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>
#include <time.h>

#define W 32
#define J_MAX 256
#define MASK56 ((1ULL << 56) - 1ULL)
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
    int curve, target, J, DB, mode;
    uint64_t seed;
    uint64_t adds, dps, entries, useless_dps, escapes, cap_restarts;
    uint64_t lag68_respawns, lag6_respawns, lag8_respawns, brent_rescues, degen;
    uint64_t k_rec;
    int solved;
    uint64_t pure_p[8];   /* buckets: p2,p3,p4,p5,p6,p7,p8,pgt8 */
    uint64_t chase_p[8];
    uint64_t dp_traps;
    uint64_t uncaught_nondiv68, brent_seen_div68;
    uint64_t dead_adds_pure, dead_adds_chase;
    uint64_t dead_walkers_end, max_period;
    uint64_t trace_xor;
} RunResult;

static inline uint64_t add_m(uint64_t a, uint64_t b, uint64_t m) {
    uint64_t s = a + b;
    return s >= m ? s - m : s;
}

static inline uint64_t sub_m(uint64_t a, uint64_t b, uint64_t m) {
    return a >= b ? a - b : a + m - b;
}

/* Exact modular multiplication for pseudo-Mersenne p = 2^56 - c, c < 2^16 */
static inline uint64_t mul_p(uint64_t a, uint64_t b, uint64_t p, uint64_t c) {
    __uint128_t prod = (__uint128_t)a * (__uint128_t)b;
    uint64_t lo = (uint64_t)prod & MASK56;
    uint64_t hi = (uint64_t)(prod >> 56);
    __uint128_t t = (__uint128_t)lo + (__uint128_t)hi * (__uint128_t)c;
    uint64_t tlo = (uint64_t)t & MASK56;
    uint64_t thi = (uint64_t)(t >> 56);
    uint64_t res = tlo + thi * c;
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

/* SplitMix64 PRNG */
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

static inline int period_bucket(uint64_t per) {
    if (per <= 2) return 0;
    if (per <= 8) return (int)(per - 2);
    return 7;
}

/* Compact open-addressing DP table */
typedef struct { uint64_t x, a, b; } DpSlot;
typedef struct {
    DpSlot *slots;
    size_t cap, len;
} DpMap;

static void dpmap_init(DpMap *m, size_t cap) {
    m->cap = cap;
    m->len = 0;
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
            uint64_t h = (m->slots[i].x * 0x9E3779B97F4A7C15ULL) >> 32;
            size_t idx = (size_t)h & mask;
            while (ns[idx].x != SENTINEL) idx = (idx + 1) & mask;
            ns[idx] = m->slots[i];
        }
    }
    free(m->slots);
    m->slots = ns;
    m->cap = ncap;
}

/* Returns true if key already existed (fills *a0, *b0); false if newly inserted. */
static inline bool dpmap_get_or_insert(DpMap *m, uint64_t x, uint64_t a, uint64_t b, uint64_t *a0, uint64_t *b0) {
    if (m->len * 2 >= m->cap) dpmap_grow(m);
    size_t mask = m->cap - 1;
    uint64_t h = (x * 0x9E3779B97F4A7C15ULL) >> 32;
    size_t idx = (size_t)h & mask;
    for (;;) {
        uint64_t cur = m->slots[idx].x;
        if (cur == x) {
            *a0 = m->slots[idx].a;
            *b0 = m->slots[idx].b;
            return true;
        }
        if (cur == SENTINEL) {
            m->slots[idx].x = x;
            m->slots[idx].a = a;
            m->slots[idx].b = b;
            m->len++;
            return false;
        }
        idx = (idx + 1) & mask;
    }
}

static inline void fold_point(uint64_t *y, uint64_t *a, uint64_t *b, uint64_t p, uint64_t r) {
    if (*y & 1ULL) {
        *y = p - *y;
        *a = (*a == 0) ? 0 : (r - *a);
        *b = (*b == 0) ? 0 : (r - *b);
    }
}

static void spawn_walker(
    Rng *rng, const Curve *cv, Point P, Point Q,
    uint64_t *ox, uint64_t *oy, uint64_t *oa, uint64_t *ob
) {
    for (;;) {
        uint64_t a = 1 + rng_mod(rng, cv->r - 1);
        uint64_t b = 1 + rng_mod(rng, cv->r - 1);
        Point pt = ec_add_slow(ec_mul_slow(a, P, cv->p, cv->c), ec_mul_slow(b, Q, cv->p, cv->c), cv->p, cv->c);
        if (!pt.inf) {
            fold_point(&pt.y, &a, &b, cv->p, cv->r);
            *ox = pt.x; *oy = pt.y; *oa = a; *ob = b;
            return;
        }
    }
}

static RunResult run_solve(const Curve *cv, const Target *tg, int j_size, int db, int mode, uint64_t trace_steps) {
    RunResult res;
    memset(&res, 0, sizeof(res));
    res.curve = tg->curve;
    res.target = tg->target;
    res.J = j_size;
    res.DB = db;
    res.mode = mode;
    res.seed = tg->seed;

    const uint64_t p = cv->p, c = cv->c, r = cv->r;
    const Point P = {cv->px, cv->py, false};
    const Point Q = {tg->qx, tg->qy, false};
    const uint32_t j_mask = (uint32_t)(j_size - 1);
    const uint64_t dp_mask = (1ULL << db) - 1ULL;
    const uint64_t cap_limit = 40ULL << db;

    Rng tab_rng = { tg->seed ^ 0x517CC1B727220A95ULL };
    Rng start_rng = { tg->seed ^ 0xA5A5A5A55A5A5A5AULL };
    Rng esc_rng = { tg->seed ^ 0x123456789ABCDEF0ULL };

    uint64_t jx[J_MAX], jy[J_MAX], ja[J_MAX], jb[J_MAX];
    for (int i = 0; i < j_size; i++) {
        for (;;) {
            uint64_t a = 1 + rng_mod(&tab_rng, r - 1);
            uint64_t b = 1 + rng_mod(&tab_rng, r - 1);
            Point pt = ec_add_slow(ec_mul_slow(a, P, p, c), ec_mul_slow(b, Q, p, c), p, c);
            if (!pt.inf) {
                jx[i] = pt.x; jy[i] = pt.y; ja[i] = a; jb[i] = b;
                break;
            }
        }
    }

    uint64_t wx[W], wy[W], wa[W], wb[W];
    uint64_t h[W][12];
    uint16_t pe_hist[W];
    bool pend_esc[W];
    uint64_t since_dp[W];
    uint8_t in_trap[W];

    /* 3-tier Brent state on exact 5-tuple S_t = (h[0], h[1], h[2], h[3], pend_esc) */
    uint64_t b1_pow[W], b1_lam[W], b1_x[W], b1_h1[W], b1_h2[W], b1_h3[W];
    bool b1_pe[W], b1_esc[W], b1_dp[W];
    uint64_t b2_pow[W], b2_lam[W], b2_x[W], b2_h1[W], b2_h2[W], b2_h3[W];
    bool b2_pe[W], b2_esc[W], b2_dp[W];
    uint64_t b3_pow[W], b3_lam[W], b3_x[W], b3_h1[W], b3_h2[W], b3_h3[W];
    bool b3_pe[W], b3_esc[W], b3_dp[W];

    #define RESET_BRENT(w) do { \
        b1_pow[w] = 1; b1_lam[w] = 0; b1_x[w] = wx[w]; b1_h1[w] = h[w][1]; b1_h2[w] = h[w][2]; b1_h3[w] = h[w][3]; b1_pe[w] = pend_esc[w]; b1_esc[w] = false; b1_dp[w] = false; \
        b2_pow[w] = 1; b2_lam[w] = 0; b2_x[w] = wx[w]; b2_h1[w] = h[w][1]; b2_h2[w] = h[w][2]; b2_h3[w] = h[w][3]; b2_pe[w] = pend_esc[w]; b2_esc[w] = false; b2_dp[w] = false; \
        b3_pow[w] = 1; b3_lam[w] = 0; b3_x[w] = wx[w]; b3_h1[w] = h[w][1]; b3_h2[w] = h[w][2]; b3_h3[w] = h[w][3]; b3_pe[w] = pend_esc[w]; b3_esc[w] = false; b3_dp[w] = false; \
    } while (0)

    #define RESET_W(w, rng_ptr) do { \
        spawn_walker((rng_ptr), cv, P, Q, &wx[w], &wy[w], &wa[w], &wb[w]); \
        h[w][0] = wx[w]; \
        for (int _k = 1; _k < 12; _k++) h[w][_k] = SENTINEL; \
        pe_hist[w] = 0; \
        pend_esc[w] = false; \
        since_dp[w] = 0; \
        in_trap[w] = 0; \
        RESET_BRENT(w); \
    } while (0)

    for (int w = 0; w < W; w++) {
        RESET_W(w, &start_rng);
    }

    DpMap dp_map;
    dpmap_init(&dp_map, db <= 18 ? 4096 : 256);

    uint64_t adds = 0;
    uint64_t trace_xor = 0;
    uint32_t step_k[W];
    bool took_esc[W];
    uint64_t dx[W], prod[W], nx[W], ny[W], na[W], nb[W];
    bool is_degen[W];

    for (;;) {
        if (trace_steps > 0 && adds >= trace_steps) break;

        /* Step 1: Select jump index & compute dx = jx[k] - wx */
        for (int w = 0; w < W; w++) {
            uint32_t base = part_idx(wx[w], j_mask);
            if (pend_esc[w]) {
                pend_esc[w] = false;
                step_k[w] = (base + 1U) & j_mask;
                took_esc[w] = true;
                res.escapes++;
            } else {
                step_k[w] = base;
                took_esc[w] = false;
            }
            uint64_t d = sub_m(jx[step_k[w]], wx[w], p);
            if (__builtin_expect(d == 0, 0)) {
                is_degen[w] = true;
                dx[w] = 1;
            } else {
                is_degen[w] = false;
                dx[w] = d;
            }
        }

        /* Step 2: 4-way ILP Montgomery batch inversion across W=32 (4 lanes of 8) */
        prod[0] = dx[0]; prod[8] = dx[8]; prod[16] = dx[16]; prod[24] = dx[24];
        for (int i = 1; i < 8; i++) {
            prod[i]      = mul_p(prod[i - 1],      dx[i],      p, c);
            prod[8 + i]  = mul_p(prod[8 + i - 1],  dx[8 + i],  p, c);
            prod[16 + i] = mul_p(prod[16 + i - 1], dx[16 + i], p, c);
            prod[24 + i] = mul_p(prod[24 + i - 1], dx[24 + i], p, c);
        }
        uint64_t p01 = mul_p(prod[7], prod[15], p, c);
        uint64_t p23 = mul_p(prod[23], prod[31], p, c);
        uint64_t inv_all = inv_mod(mul_p(p01, p23, p, c), p);
        uint64_t inv01 = mul_p(inv_all, p23, p, c);
        uint64_t inv23 = mul_p(inv_all, p01, p, c);
        uint64_t inv_lane[4];
        inv_lane[0] = mul_p(inv01, prod[15], p, c);
        inv_lane[1] = mul_p(inv01, prod[7],  p, c);
        inv_lane[2] = mul_p(inv23, prod[31], p, c);
        inv_lane[3] = mul_p(inv23, prod[23], p, c);

        for (int i = 7; i >= 0; i--) {
            for (int lane = 0; lane < 4; lane++) {
                int w = lane * 8 + i;
                uint64_t inv_dx;
                if (i > 0) {
                    inv_dx = mul_p(inv_lane[lane], prod[w - 1], p, c);
                    inv_lane[lane] = mul_p(inv_lane[lane], dx[w], p, c);
                } else {
                    inv_dx = inv_lane[lane];
                }
                uint32_t k = step_k[w];
                if (__builtin_expect(!is_degen[w], 1)) {
                    uint64_t dy = sub_m(jy[k], wy[w], p);
                    uint64_t lam = mul_p(dy, inv_dx, p, c);
                    uint64_t x3 = sub_m(sub_m(mul_p(lam, lam, p, c), wx[w], p), jx[k], p);
                    uint64_t y3 = sub_m(mul_p(lam, sub_m(wx[w], x3, p), p, c), wy[w], p);
                    uint64_t a3 = add_m(wa[w], ja[k], r);
                    uint64_t b3 = add_m(wb[w], jb[k], r);
                    fold_point(&y3, &a3, &b3, p, r);
                    nx[w] = x3; ny[w] = y3; na[w] = a3; nb[w] = b3;
                } else {
                    res.degen++;
                    Point pt = ec_add_slow((Point){wx[w], wy[w], false}, (Point){jx[k], jy[k], false}, p, c);
                    if (pt.inf) {
                        nx[w] = SENTINEL;
                    } else {
                        uint64_t a3 = add_m(wa[w], ja[k], r);
                        uint64_t b3 = add_m(wb[w], jb[k], r);
                        fold_point(&pt.y, &a3, &b3, p, r);
                        nx[w] = pt.x; ny[w] = pt.y; na[w] = a3; nb[w] = b3;
                    }
                }
            }
        }

        /* Step 3: Process each walker */
        for (int w = 0; w < W; w++) {
            adds++;
            if (in_trap[w] == 1) res.dead_adds_pure++;
            else if (in_trap[w] == 2) res.dead_adds_chase++;

            uint64_t xr = nx[w];
            if (__builtin_expect(trace_steps > 0, 0)) {
                trace_xor = ((trace_xor << 7) | (trace_xor >> 57)) ^ xr ^ (adds << 1);
            }
            if (__builtin_expect(xr == SENTINEL, 0)) {
                RESET_W(w, &esc_rng);
                continue;
            }
            wx[w] = xr; wy[w] = ny[w]; wa[w] = na[w]; wb[w] = nb[w];
            since_dp[w]++;

            bool is_dp = (xr & dp_mask) == 0;
            if (__builtin_expect(is_dp, 0)) {
                res.dps++;
                since_dp[w] = 0;
                uint64_t a0 = 0, b0 = 0;
                if (dpmap_get_or_insert(&dp_map, xr, wa[w], wb[w], &a0, &b0)) {
                    if (b0 != wb[w]) {
                        if (trace_steps == 0) {
                            uint64_t num = sub_m(wa[w], a0, r);
                            uint64_t den = sub_m(b0, wb[w], r);
                            uint64_t k_rec = (uint64_t)(((__uint128_t)num * (__uint128_t)inv_mod(den, r)) % (__uint128_t)r);
                            uint64_t dw = 0;
                            for (int u = 0; u < W; u++) if (in_trap[u] != 0) dw++;
                            res.adds = adds;
                            res.entries = dp_map.len;
                            res.k_rec = k_rec;
                            res.solved = 1;
                            res.dead_walkers_end = dw;
                            res.trace_xor = trace_xor;
                            dpmap_free(&dp_map);
                            return res;
                        }
                    } else {
                        res.useless_dps++;
                    }
                }
            }

            if (__builtin_expect(since_dp[w] >= cap_limit, 0)) {
                res.cap_restarts++;
                RESET_W(w, &esc_rng);
                continue;
            }

            /* Lag-2..4 deterministic escape check */
            bool hit24 = (xr == h[w][1]) | (xr == h[w][2]) | (xr == h[w][3]);

            /* Shift 12-register ring buffer + 12-bit pe_hist bitmask */
            for (int k = 11; k >= 1; k--) h[w][k] = h[w][k - 1];
            h[w][0] = xr;
            pe_hist[w] = (uint16_t)(((pe_hist[w] << 1) | (uint16_t)hit24) & 0xFFFU);
            if (hit24) pend_esc[w] = true;

            /* Mode 1: Full-Markov-state S_t = (x_t..x_{t-3}, pend_esc_t) lag-6/8 ring-buffer respawn */
            if (mode == 1) {
                bool m6 = (h[w][0] == h[w][6]) & (h[w][1] == h[w][7]) & (h[w][2] == h[w][8]) & (h[w][3] == h[w][9])
                          & (((pe_hist[w] ^ (pe_hist[w] >> 6)) & 1U) == 0U)
                          & (h[w][3] != SENTINEL);
                bool m8 = (h[w][0] == h[w][8]) & (h[w][1] == h[w][9]) & (h[w][2] == h[w][10]) & (h[w][3] == h[w][11])
                          & (((pe_hist[w] ^ (pe_hist[w] >> 8)) & 1U) == 0U)
                          & (h[w][3] != SENTINEL);
                if (__builtin_expect(m6 | m8, 0)) {
                    res.lag68_respawns++;
                    if (m6) res.lag6_respawns++;
                    else res.lag8_respawns++;
                    RESET_W(w, &esc_rng);
                    continue;
                }
            }

            /* 3-tier Brent observer (passive in Mode 1, active rescue in Mode 2) */
            if (in_trap[w] == 0) {
                uint64_t found_per = 0;
                bool found_esc = false;
                bool found_dp = false;

                b1_lam[w]++;
                if (took_esc[w]) b1_esc[w] = true;
                if (is_dp) b1_dp[w] = true;
                if (__builtin_expect(
                    xr == b1_x[w] && h[w][1] == b1_h1[w] && h[w][2] == b1_h2[w] && h[w][3] == b1_h3[w] && pend_esc[w] == b1_pe[w], 0)) {
                    found_per = b1_lam[w]; found_esc = b1_esc[w]; found_dp = b1_dp[w];
                } else if (b1_lam[w] == b1_pow[w]) {
                    b1_x[w] = xr; b1_h1[w] = h[w][1]; b1_h2[w] = h[w][2]; b1_h3[w] = h[w][3]; b1_pe[w] = pend_esc[w];
                    if (b1_pow[w] < 64) b1_pow[w] <<= 1;
                    b1_lam[w] = 0; b1_esc[w] = false; b1_dp[w] = false;
                }

                b2_lam[w]++;
                if (took_esc[w]) b2_esc[w] = true;
                if (is_dp) b2_dp[w] = true;
                if (__builtin_expect(
                    found_per == 0 && xr == b2_x[w] && h[w][1] == b2_h1[w] && h[w][2] == b2_h2[w] && h[w][3] == b2_h3[w] && pend_esc[w] == b2_pe[w], 0)) {
                    found_per = b2_lam[w]; found_esc = b2_esc[w]; found_dp = b2_dp[w];
                } else if (b2_lam[w] == b2_pow[w]) {
                    b2_x[w] = xr; b2_h1[w] = h[w][1]; b2_h2[w] = h[w][2]; b2_h3[w] = h[w][3]; b2_pe[w] = pend_esc[w];
                    if (b2_pow[w] < 16384) b2_pow[w] <<= 1;
                    b2_lam[w] = 0; b2_esc[w] = false; b2_dp[w] = false;
                }

                b3_lam[w]++;
                if (took_esc[w]) b3_esc[w] = true;
                if (is_dp) b3_dp[w] = true;
                if (__builtin_expect(
                    found_per == 0 && xr == b3_x[w] && h[w][1] == b3_h1[w] && h[w][2] == b3_h2[w] && h[w][3] == b3_h3[w] && pend_esc[w] == b3_pe[w], 0)) {
                    found_per = b3_lam[w]; found_esc = b3_esc[w]; found_dp = b3_dp[w];
                } else if (b3_lam[w] == b3_pow[w]) {
                    b3_x[w] = xr; b3_h1[w] = h[w][1]; b3_h2[w] = h[w][2]; b3_h3[w] = h[w][3]; b3_pe[w] = pend_esc[w];
                    b3_pow[w] <<= 1;
                    b3_lam[w] = 0; b3_esc[w] = false; b3_dp[w] = false;
                }

                if (__builtin_expect(found_per != 0, 0)) {
                    if (found_per > res.max_period) res.max_period = found_per;
                    if (found_dp) res.dp_traps++;
                    if (mode == 1) {
                        if ((6ULL % found_per == 0ULL) || (8ULL % found_per == 0ULL)) {
                            res.brent_seen_div68++;
                        } else {
                            res.uncaught_nondiv68++;
                        }
                    }
                    int bk = period_bucket(found_per);
                    if (found_esc) { in_trap[w] = 2; res.chase_p[bk]++; }
                    else           { in_trap[w] = 1; res.pure_p[bk]++; }
                    if (mode == 2) {
                        res.brent_rescues++;
                        RESET_W(w, &esc_rng);
                    }
                }
            }
        }
    }

    uint64_t dw = 0;
    for (int u = 0; u < W; u++) if (in_trap[u] != 0) dw++;
    res.adds = adds;
    res.entries = dp_map.len;
    res.dead_walkers_end = dw;
    res.trace_xor = trace_xor;
    dpmap_free(&dp_map);
    return res;
}

typedef struct {
    int curve, target, J, DB, mode;
    uint64_t trace_steps;
} Job;

static Curve g_curves[32];
static int g_ncurves = 0;
static Target g_targets[200];
static int g_ntargets = 0;
static Job *g_jobs = NULL;
static RunResult *g_results = NULL;
static int g_njobs = 0;
static int g_next_job = 0;
static int g_done_jobs = 0;
static pthread_mutex_t g_mtx = PTHREAD_MUTEX_INITIALIZER;

static void *worker_fn(void *arg) {
    (void)arg;
    for (;;) {
        pthread_mutex_lock(&g_mtx);
        int idx = g_next_job++;
        pthread_mutex_unlock(&g_mtx);
        if (idx >= g_njobs) break;

        Job jb = g_jobs[idx];
        const Curve *cv = &g_curves[jb.curve];
        const Target *tg = &g_targets[jb.curve * 5 + jb.target];
        g_results[idx] = run_solve(cv, tg, jb.J, jb.DB, jb.mode, jb.trace_steps);

        pthread_mutex_lock(&g_mtx);
        g_done_jobs++;
        int d = g_done_jobs;
        pthread_mutex_unlock(&g_mtx);
        if (d % 20 == 0 || d == g_njobs) {
            fprintf(stderr, "Progress: %d / %d jobs complete\n", d, g_njobs);
            fflush(stderr);
        }
    }
    return NULL;
}

/* Simple TSV input loader: curves_targets.tsv */
static void load_inputs(const char *path) {
    FILE *f = fopen(path, "r");
    if (!f) { perror("fopen input"); exit(1); }
    char line[512];
    while (fgets(line, sizeof(line), f)) {
        if (line[0] == 'C') {
            Curve cv;
            sscanf(line, "C %d %llu %llu %llu %llu %llu %llu",
                   &cv.idx, &cv.p, &cv.c, &cv.b, &cv.r, &cv.px, &cv.py);
            g_curves[cv.idx] = cv;
            if (cv.idx + 1 > g_ncurves) g_ncurves = cv.idx + 1;
        } else if (line[0] == 'T') {
            Target tg;
            sscanf(line, "T %d %d %llu %llu %llu",
                   &tg.curve, &tg.target, &tg.qx, &tg.qy, &tg.seed);
            g_targets[tg.curve * 5 + tg.target] = tg;
            g_ntargets++;
        }
    }
    fclose(f);
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "Usage: %s <inputs.txt> <mode:bench|traces|full> <threads> [out.tsv]\n", argv[0]);
        return 2;
    }
    load_inputs(argv[1]);
    const char *run_mode = argv[2];
    int nthreads = atoi(argv[3]);
    if (nthreads < 1) nthreads = 1;

    if (strcmp(run_mode, "traces") == 0) {
        /* 4 trace cross-checks: J=16, DB=6, steps=8192 across mode=1 and mode=2 on curves 0..3 */
        int cases[4][5] = {
            {0, 0, 16, 6, 1},
            {1, 0, 16, 6, 2},
            {2, 0, 16, 6, 1},
            {3, 0, 16, 6, 2},
        };
        for (int i = 0; i < 4; i++) {
            int ci = cases[i][0], ti = cases[i][1], J = cases[i][2], DB = cases[i][3], m = cases[i][4];
            RunResult r = run_solve(&g_curves[ci], &g_targets[ci * 5 + ti], J, DB, m, 8192);
            printf("TRACE\t%d\t%d\t%d\t%d\t%d\t%llu\t8192\t%llu\tlag68=%llu\tbrent=%llu\tudp=%llu\n",
                   ci, ti, J, DB, m, (unsigned long long)r.seed, (unsigned long long)r.trace_xor,
                   (unsigned long long)r.lag68_respawns, (unsigned long long)r.brent_rescues,
                   (unsigned long long)r.useless_dps);
        }
        return 0;
    }

    if (strcmp(run_mode, "bench") == 0) {
        g_njobs = 10; /* 5 targets x 2 modes at DB=18 on curve 0 */
        g_jobs = (Job *)calloc((size_t)g_njobs, sizeof(Job));
        int k = 0;
        for (int ti = 0; ti < 5; ti++) {
            for (int m = 1; m <= 2; m++) {
                g_jobs[k++] = (Job){0, ti, 256, 18, m, 0};
            }
        }
    } else if (strcmp(run_mode, "full") == 0) {
        /* 2 DBs x 2 modes x 20 curves x 5 targets = 400 solves */
        g_njobs = 400;
        g_jobs = (Job *)calloc((size_t)g_njobs, sizeof(Job));
        int k = 0;
        /* Put DB=24 first so longest jobs schedule cleanly across threads (LPT scheduling) */
        int dbs[2] = {24, 18};
        for (int di = 0; di < 2; di++) {
            for (int ci = 0; ci < 20; ci++) {
                for (int ti = 0; ti < 5; ti++) {
                    for (int m = 1; m <= 2; m++) {
                        g_jobs[k++] = (Job){ci, ti, 256, dbs[di], m, 0};
                    }
                }
            }
        }
    } else {
        fprintf(stderr, "Unknown run_mode: %s\n", run_mode);
        return 2;
    }

    g_results = (RunResult *)calloc((size_t)g_njobs, sizeof(RunResult));
    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);

    pthread_t *ths = (pthread_t *)malloc((size_t)nthreads * sizeof(pthread_t));
    for (int i = 0; i < nthreads; i++) pthread_create(&ths[i], NULL, worker_fn, NULL);
    for (int i = 0; i < nthreads; i++) pthread_join(ths[i], NULL);
    free(ths);

    clock_gettime(CLOCK_MONOTONIC, &ts1);
    double dt = (ts1.tv_sec - ts0.tv_sec) + 1e-9 * (ts1.tv_nsec - ts0.tv_nsec);
    uint64_t total_adds = 0;
    for (int i = 0; i < g_njobs; i++) total_adds += g_results[i].adds;
    fprintf(stderr, "Finished %d jobs in %.2f s: %.3f B adds (%.2f M adds/s)\n",
            g_njobs, dt, total_adds / 1e9, total_adds / dt / 1e6);

    FILE *out = stdout;
    if (argc >= 5) {
        out = fopen(argv[4], "w");
        if (!out) { perror("fopen out"); return 1; }
    }
    fprintf(out, "curve\ttarget\tJ\tDB\tmode\tseed\tadds\tdps\tentries\tuseless_dps\tescapes\tcap_restarts\tlag68_respawns\tlag6_respawns\tlag8_respawns\tbrent_rescues\tdegen\tk_rec\tsolved\tpure_p2\tpure_p3\tpure_p4\tpure_p5\tpure_p6\tpure_p7\tpure_p8\tpure_pgt8\tchase_p2\tchase_p3\tchase_p4\tchase_p5\tchase_p6\tchase_p7\tchase_p8\tchase_pgt8\tdp_traps\tuncaught_nondiv68\tbrent_seen_div68\tdead_adds_pure\tdead_adds_chase\tdead_walkers_end\tmax_period\ttrace_xor\n");
    for (int i = 0; i < g_njobs; i++) {
        RunResult *r = &g_results[i];
        fprintf(out, "%d\t%d\t%d\t%d\t%d\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%d",
                r->curve, r->target, r->J, r->DB, r->mode,
                (unsigned long long)r->seed, (unsigned long long)r->adds,
                (unsigned long long)r->dps, (unsigned long long)r->entries,
                (unsigned long long)r->useless_dps, (unsigned long long)r->escapes,
                (unsigned long long)r->cap_restarts, (unsigned long long)r->lag68_respawns,
                (unsigned long long)r->lag6_respawns, (unsigned long long)r->lag8_respawns,
                (unsigned long long)r->brent_rescues, (unsigned long long)r->degen,
                (unsigned long long)r->k_rec, r->solved);
        for (int b = 0; b < 8; b++) fprintf(out, "\t%llu", (unsigned long long)r->pure_p[b]);
        for (int b = 0; b < 8; b++) fprintf(out, "\t%llu", (unsigned long long)r->chase_p[b]);
        fprintf(out, "\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\n",
                (unsigned long long)r->dp_traps,
                (unsigned long long)r->uncaught_nondiv68,
                (unsigned long long)r->brent_seen_div68,
                (unsigned long long)r->dead_adds_pure,
                (unsigned long long)r->dead_adds_chase, (unsigned long long)r->dead_walkers_end,
                (unsigned long long)r->max_period, (unsigned long long)r->trace_xor);
    }
    if (out != stdout) fclose(out);
    free(g_jobs);
    free(g_results);
    return 0;
}
