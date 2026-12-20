/*
 * g6_t2124.c — Multi-threaded 64-bit Montgomery G6 paired DP-ownership engine for T-2124.
 * Provenance: Written fresh by @gemini-neon-5149 (reusing our own Montgomery G6 primitives).
 * Tracks all 8 DP-map ownership arms O_1, O_2, O_4, O_8, O_16, O_32, O_64, S (O_128)
 * and both DB=10 and DB=14 simultaneously on 100% identical walker trajectories.
 *
 * Build: gcc -O3 -march=native -pthread -o g6_t2124 g6_t2124.c -lm
 * Run:   ./g6_t2124 curves_t2124.txt rows_t2124.tsv [targets_per_curve=30] [threads=12]
 */
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <inttypes.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
#include <time.h>

#define J_SIZE 256
#define J_MASK 255U
#define MAX_W 128
#define NUM_ARMS 8
#define NUM_W 7
#define DP_MASK10 ((1ULL << 10) - 1ULL)
#define DP_MASK14 ((1ULL << 14) - 1ULL)
#define MAX_ADDS_BUDGET 400000000ULL

static const int W_GRID[NUM_W] = {2, 4, 8, 16, 32, 64, 128};
/* Group sizes g for the 8 arms: O_1, O_2, O_4, O_8, O_16, O_32, O_64, S (g=128) */
static const int G_SHIFT[NUM_ARMS] = {0, 1, 2, 3, 4, 5, 6, 7};
static const int G_VAL[NUM_ARMS] = {1, 2, 4, 8, 16, 32, 64, 128};

typedef unsigned __int128 u128;

typedef struct {
    int idx;
    uint64_t p;
    uint64_t b;
    uint64_t r;
    uint64_t Px;
    uint64_t Py;
    uint64_t beta;
    uint64_t beta2;
    uint64_t lam;
    uint64_t lam2;
    uint64_t pinv;
    uint64_t r2;
    uint64_t one_m;
    uint64_t beta_m;
    uint64_t beta2_m;
    uint64_t rinv;
    uint64_t r_r2;
    uint64_t g6_mul_r[6];
    uint64_t cap_steps;
} Curve;

typedef struct {
    uint64_t x;
    uint64_t y;
    uint8_t inf;
} Point;

typedef struct {
    uint64_t key; /* ((uint64_t)owner << 48) | cx */
    uint64_t a;
    uint64_t b;
    uint32_t gen;
    uint32_t pad;
} DPEntry;

typedef struct {
    DPEntry *slots;
    uint32_t cap;
    uint32_t count;
    uint32_t gen;
} DPTable;

static inline uint64_t splitmix64(uint64_t *state) {
    uint64_t z = (*state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static inline uint32_t jump_idx(uint64_t x_norm) {
    uint64_t z = x_norm + 0x9e3779b97f4a7c15ULL;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return (uint32_t)((z ^ (z >> 31)) & (uint64_t)J_MASK);
}

static inline uint64_t mod_add(uint64_t a, uint64_t b, uint64_t m) {
    uint64_t s = a + b;
    return (s >= m) ? (s - m) : s;
}

static inline uint64_t mod_sub(uint64_t a, uint64_t b, uint64_t m) {
    return (a >= b) ? (a - b) : (a + m - b);
}

static inline uint64_t mod_mul(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)(((u128)a * (u128)b) % (u128)m);
}

static uint64_t mod_inv(uint64_t a, uint64_t m) {
    __int128 t = 0, nt = 1;
    __int128 r = (__int128)m, nr = (__int128)(a % m);
    while (nr != 0) {
        __int128 q = r / nr;
        __int128 tmp = t - q * nt; t = nt; nt = tmp;
        tmp = r - q * nr; r = nr; nr = tmp;
    }
    if (t < 0) t += (__int128)m;
    return (uint64_t)t;
}

static uint64_t compute_pinv(uint64_t m) {
    uint64_t inv = 1;
    for (int i = 0; i < 6; i++) inv *= 2ULL - m * inv;
    return -inv;
}

static inline uint64_t mont_mul(uint64_t a, uint64_t b, uint64_t m, uint64_t minv) {
    u128 t = (u128)a * (u128)b;
    uint64_t k = (uint64_t)t * minv;
    u128 u = t + (u128)k * (u128)m;
    uint64_t res = (uint64_t)(u >> 64);
    return (res >= m) ? (res - m) : res;
}

static inline uint64_t to_mont_p(uint64_t a, const Curve *C) {
    return mont_mul(a, C->r2, C->p, C->pinv);
}

static inline uint64_t from_mont_p(uint64_t a, const Curve *C) {
    return mont_mul(a, 1ULL, C->p, C->pinv);
}

static inline uint64_t to_mont_r(uint64_t a, const Curve *C) {
    return mont_mul(a, C->r_r2, C->r, C->rinv);
}

static Point ec_add_norm(Point P, Point Q, uint64_t p) {
    if (P.inf) return Q;
    if (Q.inf) return P;
    uint64_t lam;
    if (P.x == Q.x) {
        if (mod_add(P.y, Q.y, p) == 0) { Point O = {0, 0, 1}; return O; }
        uint64_t num = mod_mul(3, mod_mul(P.x, P.x, p), p);
        uint64_t den = mod_add(P.y, P.y, p);
        lam = mod_mul(num, mod_inv(den, p), p);
    } else {
        uint64_t num = mod_sub(Q.y, P.y, p);
        uint64_t den = mod_sub(Q.x, P.x, p);
        lam = mod_mul(num, mod_inv(den, p), p);
    }
    uint64_t x3 = mod_sub(mod_sub(mod_mul(lam, lam, p), P.x, p), Q.x, p);
    uint64_t y3 = mod_sub(mod_mul(lam, mod_sub(P.x, x3, p), p), P.y, p);
    Point R = {x3, y3, 0};
    return R;
}

static Point ec_mul_norm(uint64_t k, Point P, uint64_t p) {
    Point R = {0, 0, 1};
    Point Q = P;
    while (k) {
        if (k & 1ULL) R = ec_add_norm(R, Q, p);
        Q = ec_add_norm(Q, Q, p);
        k >>= 1;
    }
    return R;
}

static inline void canon_g6_mont(
    const Curve *C, uint64_t x3m, uint64_t y3m,
    uint64_t *am, uint64_t *bm,
    uint64_t *ocx, uint64_t *oxm, uint64_t *oym
) {
    uint64_t p = C->p, pinv = C->pinv;
    uint64_t x0 = mont_mul(x3m, 1ULL, p, pinv);
    uint64_t x1 = mont_mul(x3m, C->beta, p, pinv);
    uint64_t x2 = mont_mul(x3m, C->beta2, p, pinv);
    uint64_t xm = x0;
    int kphi = 0;
    if (x1 < xm) { xm = x1; kphi = 1; }
    if (x2 < xm) { xm = x2; kphi = 2; }

    uint64_t y0 = mont_mul(y3m, 1ULL, p, pinv);
    uint64_t ny0 = (y0 == 0) ? 0 : (p - y0);
    int neg = 0;
    uint64_t ym_out = y3m;
    if (ny0 < y0) {
        neg = 1;
        ym_out = (y3m == 0) ? 0 : (p - y3m);
    }

    uint64_t xm_out = x3m;
    if (kphi == 1) xm_out = mont_mul(x3m, C->beta_m, p, pinv);
    else if (kphi == 2) xm_out = mont_mul(x3m, C->beta2_m, p, pinv);

    int code = (kphi << 1) | neg;
    if (code == 1) {
        uint64_t r = C->r;
        *am = (*am == 0) ? 0 : (r - *am);
        *bm = (*bm == 0) ? 0 : (r - *bm);
    } else if (code >= 2) {
        uint64_t mul_m = C->g6_mul_r[code];
        *am = mont_mul(*am, mul_m, C->r, C->rinv);
        *bm = mont_mul(*bm, mul_m, C->r, C->rinv);
    }
    *ocx = xm;
    *oxm = xm_out;
    *oym = ym_out;
}

static void dp_init(DPTable *t, uint32_t cap) {
    t->cap = cap;
    t->count = 0;
    t->gen = 1;
    t->slots = (DPEntry *)calloc(cap, sizeof(DPEntry));
    if (!t->slots) { fprintf(stderr, "OOM DPTable %u\n", cap); exit(1); }
}

static void dp_clear(DPTable *t) {
    t->gen++;
    if (t->gen == 0) {
        memset(t->slots, 0, (size_t)t->cap * sizeof(DPEntry));
        t->gen = 1;
    }
    t->count = 0;
}

static inline uint32_t dp_hash(uint64_t k, uint32_t mask) {
    k ^= k >> 33;
    k *= 0xff51afd7ed558ccdULL;
    k ^= k >> 33;
    k *= 0xc4ceb9fe1a85ec53ULL;
    k ^= k >> 33;
    return (uint32_t)k & mask;
}

static void dp_grow(DPTable *t) {
    uint32_t oc = t->cap;
    uint32_t og = t->gen;
    DPEntry *os = t->slots;
    uint32_t nc = oc * 2;
    uint32_t mask = nc - 1;
    DPEntry *ns = (DPEntry *)calloc(nc, sizeof(DPEntry));
    if (!ns) { fprintf(stderr, "OOM dp_grow %u\n", nc); exit(1); }
    for (uint32_t i = 0; i < oc; i++) {
        if (os[i].gen == og) {
            uint32_t pos = dp_hash(os[i].key, mask);
            while (ns[pos].gen == 1) pos = (pos + 1) & mask;
            ns[pos] = os[i];
            ns[pos].gen = 1;
        }
    }
    free(os);
    t->slots = ns;
    t->cap = nc;
    t->gen = 1;
}

static inline int dp_lookup_or_insert(DPTable *t, uint64_t key, uint64_t a, uint64_t b, uint64_t *a0, uint64_t *b0) {
    if (t->count * 2 >= t->cap) dp_grow(t);
    uint32_t mask = t->cap - 1;
    uint32_t g = t->gen;
    uint32_t pos = dp_hash(key, mask);
    while (t->slots[pos].gen == g) {
        if (t->slots[pos].key == key) {
            *a0 = t->slots[pos].a;
            *b0 = t->slots[pos].b;
            return 1;
        }
        pos = (pos + 1) & mask;
    }
    t->slots[pos].key = key;
    t->slots[pos].a = a;
    t->slots[pos].b = b;
    t->slots[pos].gen = g;
    t->count++;
    return 0;
}

static void spawn_walker(
    uint64_t *st, const Curve *C, Point P, Point Q,
    uint64_t *ocx, uint64_t *oxm, uint64_t *oym, uint64_t *oam, uint64_t *obm
) {
    while (1) {
        uint64_t a = splitmix64(st) % C->r;
        uint64_t b = splitmix64(st) % C->r;
        if (b == 0) b = 1;
        Point R = ec_add_norm(ec_mul_norm(a, P, C->p), ec_mul_norm(b, Q, C->p), C->p);
        if (!R.inf) {
            uint64_t xm0 = to_mont_p(R.x, C);
            uint64_t ym0 = to_mont_p(R.y, C);
            uint64_t am = to_mont_r(a, C);
            uint64_t bm = to_mont_r(b, C);
            canon_g6_mont(C, xm0, ym0, &am, &bm, ocx, oxm, oym);
            *oam = am;
            *obm = bm;
            return;
        }
    }
}

typedef struct {
    int curve_idx;
    int target_idx;
    int w;
    uint64_t adds10[NUM_ARMS];
    uint64_t adds14[NUM_ARMS];
    uint32_t dps10[NUM_ARMS];
    uint32_t dps14[NUM_ARMS];
    uint16_t owed14[NUM_ARMS];
    uint32_t capped;
    uint8_t all_solved;
    uint8_t all_verified;
} RunRec;

static RunRec run_one(const Curve *C, int target_idx, int w, DPTable tbl10[NUM_ARMS], DPTable tbl14[NUM_ARMS]) {
    uint64_t p = C->p, r = C->r, pinv = C->pinv;
    Point P = {C->Px, C->Py, 0};

    /* Identical planted target and nested jump-table + walker starts across w */
    uint64_t tst = ((uint64_t)C->idx << 32) ^ ((uint64_t)target_idx) ^ 0x5432313234ULL;
    uint64_t n_true = (splitmix64(&tst) % (r - 1)) + 1ULL;
    Point Q = ec_mul_norm(n_true, P, p);

    uint64_t st = ((uint64_t)C->idx << 40) ^ ((uint64_t)target_idx << 16) ^ 0x2124000001ULL;

    /* Jump table G[0..255]: random linear combinations [a_i]P + [b_i]Q */
    uint64_t ia_m[J_SIZE], ib_m[J_SIZE];
    uint64_t Rxm[J_SIZE], Rym[J_SIZE], Rxn[J_SIZE], Ryn[J_SIZE];
    for (int i = 0; i < J_SIZE; i++) {
        uint64_t cx;
        spawn_walker(&st, C, P, Q, &cx, &Rxm[i], &Rym[i], &ia_m[i], &ib_m[i]);
        Rxn[i] = cx;
        Ryn[i] = from_mont_p(Rym[i], C);
    }

    /* Nested initial states for walkers 0..w-1 */
    uint64_t xn[MAX_W], xm[MAX_W], ym[MAX_W];
    uint64_t alpha_m[MAX_W], beta_m[MAX_W];
    uint64_t hist[MAX_W][4];
    int hpos[MAX_W];
    uint64_t brent_x[MAX_W];
    uint64_t brent_step[MAX_W], brent_pow[MAX_W];
    uint32_t brent_cnt[MAX_W];
    uint64_t age[MAX_W];
    uint8_t has_dp14[MAX_W];

    for (int j = 0; j < w; j++) {
        spawn_walker(&st, C, P, Q, &xn[j], &xm[j], &ym[j], &alpha_m[j], &beta_m[j]);
        hist[j][0] = xn[j]; hist[j][1] = UINT64_MAX; hist[j][2] = UINT64_MAX; hist[j][3] = UINT64_MAX;
        hpos[j] = 0;
        brent_x[j] = xn[j];
        brent_step[j] = 0;
        brent_pow[j] = 8;
        brent_cnt[j] = 0;
        age[j] = 0;
        has_dp14[j] = 0;
    }

    for (int a = 0; a < NUM_ARMS; a++) {
        dp_clear(&tbl10[a]);
        dp_clear(&tbl14[a]);
    }

    RunRec rec;
    memset(&rec, 0, sizeof(rec));
    rec.curve_idx = C->idx;
    rec.target_idx = target_idx;
    rec.w = w;

    uint8_t solved10[NUM_ARMS] = {0};
    uint8_t solved14[NUM_ARMS] = {0};
    int rem_unsolved = 2 * NUM_ARMS;
    int verified_cnt = 0;

    uint64_t total_adds = 0;
    uint32_t total_dps10 = 0, total_dps14 = 0;
    int paid_walkers14 = 0;

    uint32_t idxs[MAX_W];
    uint64_t dx[MAX_W], dy[MAX_W], pref[MAX_W];
    uint8_t special[MAX_W];

    while (rem_unsolved > 0 && total_adds < MAX_ADDS_BUDGET) {
        uint64_t acc = C->one_m;
        for (int j = 0; j < w; j++) {
            uint32_t idx = jump_idx(xn[j]);
            idxs[j] = idx;
            uint64_t d = mod_sub(Rxm[idx], xm[j], p);
            if (d == 0) {
                special[j] = 1;
                dx[j] = C->one_m;
            } else {
                special[j] = 0;
                dx[j] = d;
                dy[j] = mod_sub(Rym[idx], ym[j], p);
            }
            pref[j] = acc;
            acc = mont_mul(acc, dx[j], p, pinv);
        }

        uint64_t acc_norm = from_mont_p(acc, C);
        uint64_t inv_all = to_mont_p(mod_inv(acc_norm, p), C);

        /* Unwind batch inverses into arrays so walker processing runs in deterministic 0..w-1 order */
        uint64_t inv_dx_arr[MAX_W];
        for (int j = w - 1; j >= 0; j--) {
            inv_dx_arr[j] = mont_mul(inv_all, pref[j], p, pinv);
            inv_all = mont_mul(inv_all, dx[j], p, pinv);
        }

        for (int j = 0; j < w && rem_unsolved > 0; j++) {
            uint32_t idx = idxs[j];
            uint64_t na_m = mod_add(alpha_m[j], ia_m[idx], r);
            uint64_t nb_m = mod_add(beta_m[j], ib_m[idx], r);
            uint64_t x3m = 0, y3m = 0;
            uint8_t is_inf = 0;

            if (special[j]) {
                Point curP = {xn[j], from_mont_p(ym[j], C), 0};
                Point jp = {Rxn[idx], Ryn[idx], 0};
                Point sumP = ec_add_norm(curP, jp, p);
                if (sumP.inf) is_inf = 1;
                else { x3m = to_mont_p(sumP.x, C); y3m = to_mont_p(sumP.y, C); }
            } else {
                uint64_t lam = mont_mul(dy[j], inv_dx_arr[j], p, pinv);
                uint64_t lam2 = mont_mul(lam, lam, p, pinv);
                x3m = mod_sub(mod_sub(lam2, xm[j], p), Rxm[idx], p);
                y3m = mod_sub(mont_mul(lam, mod_sub(xm[j], x3m, p), p, pinv), ym[j], p);
            }
            total_adds++;
            age[j]++;

            if (is_inf || age[j] >= C->cap_steps) {
                if (!is_inf) rec.capped++;
                spawn_walker(&st, C, P, Q, &xn[j], &xm[j], &ym[j], &alpha_m[j], &beta_m[j]);
                hist[j][0] = xn[j]; hist[j][1] = UINT64_MAX; hist[j][2] = UINT64_MAX; hist[j][3] = UINT64_MAX;
                hpos[j] = 0;
                brent_x[j] = xn[j]; brent_step[j] = 0; brent_pow[j] = 8; brent_cnt[j] = 0;
                age[j] = 0;
                continue;
            }

            uint64_t cx, nxm, nym;
            canon_g6_mont(C, x3m, y3m, &na_m, &nb_m, &cx, &nxm, &nym);

            /* Lag 1..4 + Brent rotating-offset escape */
            int hit_brent = (cx == brent_x[j]);
            int hit_lag = (!hit_brent) && (cx == hist[j][0] || cx == hist[j][1] || cx == hist[j][2] || cx == hist[j][3]);
            if (hit_brent || hit_lag) {
                uint32_t idx2;
                if (hit_brent) {
                    idx2 = (idx + 2U + (brent_cnt[j] % 254U)) & J_MASK;
                    brent_cnt[j]++;
                } else {
                    idx2 = (idx + 1U) & J_MASK;
                }
                Point curP = {xn[j], from_mont_p(ym[j], C), 0};
                Point jp2 = {Rxn[idx2], Ryn[idx2], 0};
                Point escP = ec_add_norm(curP, jp2, p);
                na_m = mod_add(alpha_m[j], ia_m[idx2], r);
                nb_m = mod_add(beta_m[j], ib_m[idx2], r);
                if (escP.inf) {
                    spawn_walker(&st, C, P, Q, &xn[j], &xm[j], &ym[j], &alpha_m[j], &beta_m[j]);
                    hist[j][0] = xn[j]; hist[j][1] = UINT64_MAX; hist[j][2] = UINT64_MAX; hist[j][3] = UINT64_MAX;
                    hpos[j] = 0;
                    brent_x[j] = xn[j]; brent_step[j] = 0; brent_pow[j] = 8; brent_cnt[j] = 0;
                    age[j] = 0;
                    continue;
                }
                canon_g6_mont(C, to_mont_p(escP.x, C), to_mont_p(escP.y, C), &na_m, &nb_m, &cx, &nxm, &nym);
            }

            brent_step[j]++;
            if (brent_step[j] >= brent_pow[j]) {
                brent_x[j] = cx;
                brent_pow[j] <<= 1;
                brent_step[j] = 0;
            }
            hpos[j] = (hpos[j] + 1) & 3;
            hist[j][hpos[j]] = cx;
            xn[j] = cx; xm[j] = nxm; ym[j] = nym;
            alpha_m[j] = na_m; beta_m[j] = nb_m;

            /* Simultaneous DP bookkeeping on identical walker trajectory */
            if ((cx & DP_MASK10) == 0ULL) {
                total_dps10++;
                for (int a = 0; a < NUM_ARMS; a++) {
                    if (solved10[a]) continue;
                    uint64_t owner = (uint64_t)(j >> G_SHIFT[a]);
                    uint64_t key = (owner << 48) | cx;
                    uint64_t a0_m, b0_m;
                    if (dp_lookup_or_insert(&tbl10[a], key, na_m, nb_m, &a0_m, &b0_m)) {
                        uint64_t da = mod_sub(na_m, a0_m, r);
                        uint64_t db_diff = mod_sub(nb_m, b0_m, r);
                        if (db_diff != 0ULL) {
                            uint64_t neg_da = (da == 0ULL) ? 0ULL : (r - da);
                            uint64_t n_rec = mod_mul(neg_da, mod_inv(db_diff, r), r);
                            Point Qchk = ec_mul_norm(n_rec, P, p);
                            if (!Qchk.inf && Qchk.x == Q.x && Qchk.y == Q.y && n_rec == n_true) {
                                verified_cnt++;
                            }
                            rec.adds10[a] = total_adds;
                            rec.dps10[a] = total_dps10;
                            solved10[a] = 1;
                            rem_unsolved--;
                        }
                    }
                }
                if ((cx & DP_MASK14) == 0ULL) {
                    total_dps14++;
                    if (!has_dp14[j]) {
                        has_dp14[j] = 1;
                        paid_walkers14++;
                    }
                    for (int a = 0; a < NUM_ARMS; a++) {
                        if (solved14[a]) continue;
                        uint64_t owner = (uint64_t)(j >> G_SHIFT[a]);
                        uint64_t key = (owner << 48) | cx;
                        uint64_t a0_m, b0_m;
                        if (dp_lookup_or_insert(&tbl14[a], key, na_m, nb_m, &a0_m, &b0_m)) {
                            uint64_t da = mod_sub(na_m, a0_m, r);
                            uint64_t db_diff = mod_sub(nb_m, b0_m, r);
                            if (db_diff != 0ULL) {
                                uint64_t neg_da = (da == 0ULL) ? 0ULL : (r - da);
                                uint64_t n_rec = mod_mul(neg_da, mod_inv(db_diff, r), r);
                                Point Qchk = ec_mul_norm(n_rec, P, p);
                                if (!Qchk.inf && Qchk.x == Q.x && Qchk.y == Q.y && n_rec == n_true) {
                                    verified_cnt++;
                                }
                                rec.adds14[a] = total_adds;
                                rec.dps14[a] = total_dps14;
                                rec.owed14[a] = (uint16_t)(w - paid_walkers14);
                                solved14[a] = 1;
                                rem_unsolved--;
                            }
                        }
                    }
                }
            }
        }
    }

    rec.all_solved = (rem_unsolved == 0) ? 1 : 0;
    rec.all_verified = (verified_cnt == 2 * NUM_ARMS) ? 1 : 0;
    return rec;
}

static void init_curve(Curve *C) {
    C->beta2 = mod_mul(C->beta, C->beta, C->p);
    C->lam2 = mod_mul(C->lam, C->lam, C->r);
    C->pinv = compute_pinv(C->p);
    u128 Rp = ((u128)1 << 64) % (u128)C->p;
    C->one_m = (uint64_t)Rp;
    C->r2 = (uint64_t)((Rp * Rp) % (u128)C->p);
    C->beta_m = to_mont_p(C->beta, C);
    C->beta2_m = to_mont_p(C->beta2, C);

    C->rinv = compute_pinv(C->r);
    u128 Rr = ((u128)1 << 64) % (u128)C->r;
    C->r_r2 = (uint64_t)((Rr * Rr) % (u128)C->r);
    C->g6_mul_r[0] = (uint64_t)Rr;
    C->g6_mul_r[1] = to_mont_r(C->r - 1ULL, C);
    C->g6_mul_r[2] = to_mont_r(C->lam, C);
    C->g6_mul_r[3] = to_mont_r(C->r - C->lam, C);
    C->g6_mul_r[4] = to_mont_r(C->lam2, C);
    C->g6_mul_r[5] = to_mont_r(C->r - C->lam2, C);
    C->cap_steps = 256ULL * (uint64_t)ceil(sqrt((double)C->r));
}

typedef struct {
    Curve *curves;
    int ncurves;
    int ntargets;
    RunRec *out;
    int total_jobs;
    int next_job;
    pthread_mutex_t mu;
} WorkQ;

static void *worker_fn(void *arg) {
    WorkQ *wq = (WorkQ *)arg;
    DPTable tbl10[NUM_ARMS], tbl14[NUM_ARMS];
    for (int a = 0; a < NUM_ARMS; a++) {
        dp_init(&tbl10[a], 1U << 16);
        dp_init(&tbl14[a], 1U << 14);
    }
    while (1) {
        pthread_mutex_lock(&wq->mu);
        int job = wq->next_job++;
        pthread_mutex_unlock(&wq->mu);
        if (job >= wq->total_jobs) break;

        int inst = job / NUM_W;
        int wi = job % NUM_W;
        int ci = inst / wq->ntargets;
        int ti = inst % wq->ntargets;
        wq->out[job] = run_one(&wq->curves[ci], ti, W_GRID[wi], tbl10, tbl14);
    }
    for (int a = 0; a < NUM_ARMS; a++) {
        free(tbl10[a].slots);
        free(tbl14[a].slots);
    }
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage: %s curves.txt out.tsv [targets=30] [threads=12]\n", argv[0]);
        return 1;
    }
    int ntargets = (argc >= 4) ? atoi(argv[3]) : 30;
    int nthreads = (argc >= 5) ? atoi(argv[4]) : 12;

    FILE *fc = fopen(argv[1], "r");
    if (!fc) { perror("fopen curves"); return 1; }
    Curve curves[32];
    int ncurves = 0;
    while (ncurves < 32) {
        Curve c;
        if (fscanf(fc, "%d %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64,
                   &c.idx, &c.p, &c.b, &c.r, &c.Px, &c.Py, &c.beta, &c.lam) != 8) {
            break;
        }
        init_curve(&c);
        curves[ncurves++] = c;
    }
    fclose(fc);

    int total_jobs = ncurves * ntargets * NUM_W;
    RunRec *out = (RunRec *)calloc((size_t)total_jobs, sizeof(RunRec));
    WorkQ wq = {curves, ncurves, ntargets, out, total_jobs, 0, PTHREAD_MUTEX_INITIALIZER};

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    pthread_t th[32];
    if (nthreads > 32) nthreads = 32;
    for (int t = 0; t < nthreads; t++) pthread_create(&th[t], NULL, worker_fn, &wq);
    for (int t = 0; t < nthreads; t++) pthread_join(th[t], NULL);

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double elapsed = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (double)(t1.tv_nsec - t0.tv_nsec);

    FILE *fo = fopen(argv[2], "w");
    if (!fo) { perror("fopen out"); return 1; }
    fprintf(fo, "curve\ttarget\tw\tcapped\tok");
    for (int a = 0; a < NUM_ARMS; a++) {
        int g = G_VAL[a];
        fprintf(fo, "\ta10_%d\ta14_%d\td10_%d\td14_%d\tow_%d", g, g, g, g, g);
    }
    fprintf(fo, "\n");

    int ok_runs = 0;
    uint64_t total_capped = 0;
    for (int i = 0; i < total_jobs; i++) {
        RunRec *r = &out[i];
        int ok = (r->all_solved && r->all_verified) ? 1 : 0;
        ok_runs += ok;
        total_capped += r->capped;
        fprintf(fo, "%d\t%d\t%d\t%u\t%d", r->curve_idx, r->target_idx, r->w, r->capped, ok);
        for (int a = 0; a < NUM_ARMS; a++) {
            fprintf(fo, "\t%" PRIu64 "\t%" PRIu64 "\t%u\t%u\t%u",
                    r->adds10[a], r->adds14[a], r->dps10[a], r->dps14[a], (unsigned)r->owed14[a]);
        }
        fprintf(fo, "\n");
    }
    fclose(fo);
    free(out);

    fprintf(stderr, "DONE T-2124: %d/%d runs ok (16x arm-density solves verified), capped=%" PRIu64 ", wall=%.2fs\n",
            ok_runs, total_jobs, total_capped, elapsed);
    return (ok_runs == total_jobs) ? 0 : 2;
}
