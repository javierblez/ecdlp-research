/*
 * g6_t2290.c — Idle-host wall-clock benchmark for T-2290 (44- and 48-bit j=0 escape cells).
 * Provenance: Written fresh by @gemini-neon-5149 (adapted from our own verified T-2101/S-02879
 * 64-bit Montgomery G6 engine, upgraded to 64 walkers, J=64, ESCW=4, dual escape arms,
 * Montgomery scalar tracking mod r, and a 2^22-slot generation-tagged DP hash table).
 * Arithmetic: 64-bit Montgomery multiplication (R = 2^64, unsigned __int128 REDC) with
 * 64-way Montgomery batch inversion in affine coordinates on y^2 = x^3 + b (p == 1 mod 3).
 *
 * Usage: gcc -O3 -march=native -o g6_t2290 g6_t2290.c -lm
 *        ./g6_t2290 curves_t2290.txt out_t2290.tsv [targets_per_curve]
 */
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <inttypes.h>
#include <string.h>
#include <math.h>
#include <time.h>

#define W_WALK 64
#define J_SIZE 64
#define J_MASK 63U
#define DP_SLOTS_INIT (1U << 22) /* 4,194,304 slots (~128 MB), sized for 48-bit DB=4 upper tail */

typedef unsigned __int128 u128;

typedef struct {
    int idx;
    int bits;
    uint64_t p;
    uint64_t b;
    uint64_t r;
    uint64_t Px;
    uint64_t Py;
    uint64_t beta;
    uint64_t beta2;
    uint64_t lam;
    uint64_t lam2;
    /* Montgomery constants mod p */
    uint64_t pinv;
    uint64_t r2;
    uint64_t one_m;
    uint64_t beta_m;
    uint64_t beta2_m;
    /* Montgomery constants mod r */
    uint64_t rinv;
    uint64_t r_r2;
    uint64_t g6_mul_r[6]; /* indexed by (kphi << 1) | neg */
} Curve;

typedef struct {
    uint64_t x;
    uint64_t y;
    uint8_t inf;
} Point;

typedef struct {
    uint64_t x;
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

static inline uint32_t jump_idx(uint64_t x_norm, int db) {
    uint64_t z = (x_norm >> db) + 0x9e3779b97f4a7c15ULL;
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

/* Fast Montgomery canonicalization: takes (x3m, y3m) in Montgomery form,
   updates Montgomery scalars (am, bm) mod r, outputs normal cx and Montgomery (oxm, oym). */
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
    if (!t->slots) {
        fprintf(stderr, "OOM allocating DP table of %u slots\n", cap);
        exit(1);
    }
}

static void dp_clear(DPTable *t) {
    t->gen++;
    if (t->gen == 0) {
        memset(t->slots, 0, (size_t)t->cap * sizeof(DPEntry));
        t->gen = 1;
    }
    t->count = 0;
}

static inline uint32_t dp_hash(uint64_t x, uint32_t mask) {
    x ^= x >> 33;
    x *= 0xff51afd7ed558ccdULL;
    x ^= x >> 33;
    return (uint32_t)x & mask;
}

static void dp_grow(DPTable *t) {
    uint32_t oc = t->cap;
    uint32_t og = t->gen;
    DPEntry *os = t->slots;
    uint32_t nc = oc * 2;
    uint32_t mask = nc - 1;
    DPEntry *ns = (DPEntry *)calloc(nc, sizeof(DPEntry));
    if (!ns) {
        fprintf(stderr, "OOM growing DP table to %u slots\n", nc);
        exit(1);
    }
    for (uint32_t i = 0; i < oc; i++) {
        if (os[i].gen == og) {
            uint32_t pos = dp_hash(os[i].x, mask);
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

static inline int dp_lookup_or_insert(DPTable *t, uint64_t x, uint64_t a, uint64_t b, uint64_t *a0, uint64_t *b0) {
    if (t->count * 4 >= t->cap * 3) dp_grow(t);
    uint32_t mask = t->cap - 1;
    uint32_t g = t->gen;
    uint32_t pos = dp_hash(x, mask);
    while (t->slots[pos].gen == g) {
        if (t->slots[pos].x == x) {
            *a0 = t->slots[pos].a;
            *b0 = t->slots[pos].b;
            return 1;
        }
        pos = (pos + 1) & mask;
    }
    t->slots[pos].x = x;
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

static double read_loadavg_1m(void) {
    FILE *f = fopen("/proc/loadavg", "r");
    if (!f) return -1.0;
    double l1 = -1.0;
    if (fscanf(f, "%lf", &l1) != 1) l1 = -1.0;
    fclose(f);
    return l1;
}

static inline uint64_t diff_ns(struct timespec a, struct timespec b) {
    int64_t ds = (int64_t)b.tv_sec - (int64_t)a.tv_sec;
    int64_t dn = (int64_t)b.tv_nsec - (int64_t)a.tv_nsec;
    int64_t tot = ds * 1000000000LL + dn;
    return (tot > 0) ? (uint64_t)tot : 1ULL;
}

typedef struct {
    uint64_t adds;
    uint64_t wall_ns;
    uint64_t cpu_ns;
    uint64_t n_rec;
    double load_before;
    double load_after;
    uint32_t dps;
    uint32_t escapes;
    uint32_t capped;
    uint8_t solved;
    uint8_t verified;
} InstOut;

static InstOut run_instance(const Curve *C, int db, int arm, int target_idx, DPTable *tbl) {
    uint64_t p = C->p, r = C->r, pinv = C->pinv;
    Point P = {C->Px, C->Py, 0};
    uint64_t dp_mask = (1ULL << db) - 1ULL;
    uint32_t cap = 16U << db;

    /* Planted target scalar n_true (identical across paired arms) */
    uint64_t tst = ((uint64_t)C->idx << 32) ^ ((uint64_t)target_idx << 8) ^ ((uint64_t)db) ^ 0x5432323930ULL;
    uint64_t n_true = (splitmix64(&tst) % (r - 1)) + 1ULL;
    Point Q = ec_mul_norm(n_true, P, p);

    /* Paired walk seed (identical jump table and starting states across det & rand arms) */
    uint64_t st = ((uint64_t)C->idx << 40) ^ ((uint64_t)target_idx << 20) ^ ((uint64_t)db << 4) ^ 0x9E3779B95149ULL;

    dp_clear(tbl);
    double load_before = read_loadavg_1m();
    struct timespec tw0, tw1, tc0, tc1;
    clock_gettime(CLOCK_MONOTONIC, &tw0);
    clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &tc0);

    uint64_t ia_m[J_SIZE], ib_m[J_SIZE];
    uint64_t Rxm[J_SIZE], Rym[J_SIZE], Rxn[J_SIZE], Ryn[J_SIZE];
    for (int i = 0; i < J_SIZE; i++) {
        uint64_t cx;
        spawn_walker(&st, C, P, Q, &cx, &Rxm[i], &Rym[i], &ia_m[i], &ib_m[i]);
        Rxn[i] = cx;
        Ryn[i] = from_mont_p(Rym[i], C);
    }

    uint64_t xn[W_WALK], xm[W_WALK], ym[W_WALK];
    uint64_t alpha_m[W_WALK], beta_m[W_WALK];
    uint64_t hist[W_WALK][4];
    uint64_t walk_rng[W_WALK];
    int hpos[W_WALK];
    uint32_t since_dp[W_WALK];

    for (int w = 0; w < W_WALK; w++) {
        spawn_walker(&st, C, P, Q, &xn[w], &xm[w], &ym[w], &alpha_m[w], &beta_m[w]);
        hist[w][0] = xn[w];
        hist[w][1] = UINT64_MAX;
        hist[w][2] = UINT64_MAX;
        hist[w][3] = UINT64_MAX;
        hpos[w] = 0;
        since_dp[w] = 0;
        walk_rng[w] = splitmix64(&st) ^ ((uint64_t)w * 0xBF58476D1CE4E5B9ULL);
    }

    uint64_t adds = 0;
    uint32_t escapes = 0, capped = 0;
    uint64_t n_rec = 0;
    uint8_t solved = 0;

    uint32_t idxs[W_WALK];
    uint64_t dx[W_WALK], dy[W_WALK], pref[W_WALK];
    uint8_t special[W_WALK];

    while (!solved) {
        uint64_t acc = C->one_m;
        for (int w = 0; w < W_WALK; w++) {
            uint32_t idx = jump_idx(xn[w], db);
            idxs[w] = idx;
            uint64_t d = mod_sub(Rxm[idx], xm[w], p);
            if (d == 0) {
                special[w] = 1;
                dx[w] = C->one_m;
            } else {
                special[w] = 0;
                dx[w] = d;
                dy[w] = mod_sub(Rym[idx], ym[w], p);
            }
            pref[w] = acc;
            acc = mont_mul(acc, dx[w], p, pinv);
        }

        uint64_t acc_norm = from_mont_p(acc, C);
        uint64_t inv_all = to_mont_p(mod_inv(acc_norm, p), C);

        for (int w = W_WALK - 1; w >= 0; w--) {
            uint64_t inv_dx = mont_mul(inv_all, pref[w], p, pinv);
            inv_all = mont_mul(inv_all, dx[w], p, pinv);

            uint32_t idx = idxs[w];
            uint64_t na_m = mod_add(alpha_m[w], ia_m[idx], r);
            uint64_t nb_m = mod_add(beta_m[w], ib_m[idx], r);
            uint64_t x3m = 0, y3m = 0;
            uint8_t is_inf = 0;

            if (special[w]) {
                Point curP = {xn[w], from_mont_p(ym[w], C), 0};
                Point jp = {Rxn[idx], Ryn[idx], 0};
                Point sumP = ec_add_norm(curP, jp, p);
                if (sumP.inf) is_inf = 1;
                else { x3m = to_mont_p(sumP.x, C); y3m = to_mont_p(sumP.y, C); }
            } else {
                uint64_t lam = mont_mul(dy[w], inv_dx, p, pinv);
                uint64_t lam2 = mont_mul(lam, lam, p, pinv);
                x3m = mod_sub(mod_sub(lam2, xm[w], p), Rxm[idx], p);
                y3m = mod_sub(mont_mul(lam, mod_sub(xm[w], x3m, p), p, pinv), ym[w], p);
            }
            adds++;

            if (is_inf) {
                spawn_walker(&st, C, P, Q, &xn[w], &xm[w], &ym[w], &alpha_m[w], &beta_m[w]);
                hist[w][0] = xn[w]; hist[w][1] = UINT64_MAX; hist[w][2] = UINT64_MAX; hist[w][3] = UINT64_MAX;
                hpos[w] = 0;
                since_dp[w] = 0;
                continue;
            }

            uint64_t cx, nxm, nym;
            canon_g6_mont(C, x3m, y3m, &na_m, &nb_m, &cx, &nxm, &nym);

            /* ESCW = 4 cycle check (lags 1..4) */
            if (cx == hist[w][0] || cx == hist[w][1] || cx == hist[w][2] || cx == hist[w][3]) {
                escapes++;
                uint32_t idx2;
                if (arm == 0) {
                    idx2 = (idx + 1U) & J_MASK;
                } else {
                    idx2 = (idx + 1U + (uint32_t)(splitmix64(&walk_rng[w]) % (uint64_t)(J_SIZE - 1))) & J_MASK;
                }
                Point curP = {xn[w], from_mont_p(ym[w], C), 0};
                Point jp2 = {Rxn[idx2], Ryn[idx2], 0};
                Point escP = ec_add_norm(curP, jp2, p);
                adds++;
                na_m = mod_add(alpha_m[w], ia_m[idx2], r);
                nb_m = mod_add(beta_m[w], ib_m[idx2], r);
                if (escP.inf) {
                    spawn_walker(&st, C, P, Q, &xn[w], &xm[w], &ym[w], &alpha_m[w], &beta_m[w]);
                    hist[w][0] = xn[w]; hist[w][1] = UINT64_MAX; hist[w][2] = UINT64_MAX; hist[w][3] = UINT64_MAX;
                    hpos[w] = 0;
                    since_dp[w] = 0;
                    continue;
                }
                canon_g6_mont(C, to_mont_p(escP.x, C), to_mont_p(escP.y, C), &na_m, &nb_m, &cx, &nxm, &nym);
            }

            hpos[w] = (hpos[w] + 1) & 3;
            hist[w][hpos[w]] = cx;
            xn[w] = cx; xm[w] = nxm; ym[w] = nym;
            alpha_m[w] = na_m; beta_m[w] = nb_m;
            since_dp[w]++;

            if ((cx & dp_mask) == 0ULL) {
                since_dp[w] = 0;
                uint64_t a0_m, b0_m;
                if (dp_lookup_or_insert(tbl, cx, na_m, nb_m, &a0_m, &b0_m)) {
                    uint64_t da = mod_sub(na_m, a0_m, r);
                    uint64_t db_diff = mod_sub(nb_m, b0_m, r);
                    if (db_diff != 0ULL) {
                        /* Factor R cancels in -(da*R) / (db_diff*R) mod r */
                        uint64_t neg_da = (da == 0ULL) ? 0ULL : (r - da);
                        n_rec = mod_mul(neg_da, mod_inv(db_diff, r), r);
                        solved = 1;
                        break;
                    } else {
                        spawn_walker(&st, C, P, Q, &xn[w], &xm[w], &ym[w], &alpha_m[w], &beta_m[w]);
                        hist[w][0] = xn[w]; hist[w][1] = UINT64_MAX; hist[w][2] = UINT64_MAX; hist[w][3] = UINT64_MAX;
                        hpos[w] = 0;
                        since_dp[w] = 0;
                    }
                }
            } else if (since_dp[w] >= cap) {
                capped++;
                spawn_walker(&st, C, P, Q, &xn[w], &xm[w], &ym[w], &alpha_m[w], &beta_m[w]);
                hist[w][0] = xn[w]; hist[w][1] = UINT64_MAX; hist[w][2] = UINT64_MAX; hist[w][3] = UINT64_MAX;
                hpos[w] = 0;
                since_dp[w] = 0;
            }
        }
    }

    clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &tc1);
    clock_gettime(CLOCK_MONOTONIC, &tw1);
    double load_after = read_loadavg_1m();

    /* Verify recovered scalar outside timed solve window */
    Point Qchk = ec_mul_norm(n_rec, P, p);
    uint8_t ok = (solved && !Qchk.inf && Qchk.x == Q.x && Qchk.y == Q.y && n_rec == n_true) ? 1 : 0;

    InstOut out;
    out.adds = adds;
    out.wall_ns = diff_ns(tw0, tw1);
    out.cpu_ns = diff_ns(tc0, tc1);
    out.n_rec = n_rec;
    out.load_before = load_before;
    out.load_after = load_after;
    out.dps = tbl->count;
    out.escapes = escapes;
    out.capped = capped;
    out.solved = solved;
    out.verified = ok;
    return out;
}

static void init_curve_mont(Curve *C) {
    C->beta2 = mod_mul(C->beta, C->beta, C->p);
    C->lam2 = mod_mul(C->lam, C->lam, C->r);
    C->pinv = compute_pinv(C->p);
    u128 R_p = ((u128)1 << 64) % (u128)C->p;
    C->one_m = (uint64_t)R_p;
    C->r2 = (uint64_t)((R_p * R_p) % (u128)C->p);
    C->beta_m = to_mont_p(C->beta, C);
    C->beta2_m = to_mont_p(C->beta2, C);

    C->rinv = compute_pinv(C->r);
    u128 R_r = ((u128)1 << 64) % (u128)C->r;
    C->r_r2 = (uint64_t)((R_r * R_r) % (u128)C->r);
    C->g6_mul_r[0] = (uint64_t)R_r;
    C->g6_mul_r[1] = to_mont_r(C->r - 1ULL, C);
    C->g6_mul_r[2] = to_mont_r(C->lam, C);
    C->g6_mul_r[3] = to_mont_r(C->r - C->lam, C);
    C->g6_mul_r[4] = to_mont_r(C->lam2, C);
    C->g6_mul_r[5] = to_mont_r(C->r - C->lam2, C);
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage: %s curves.txt out.tsv [targets_per_curve]\n", argv[0]);
        return 1;
    }
    int targets_per_curve = (argc >= 4) ? atoi(argv[3]) : 6;

    FILE *fc = fopen(argv[1], "r");
    if (!fc) { perror("fopen curves"); return 1; }
    Curve curves[64];
    int ncurves = 0;
    while (ncurves < 64) {
        Curve c;
        if (fscanf(fc, "%d %d %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64,
                   &c.idx, &c.bits, &c.p, &c.b, &c.r, &c.Px, &c.Py, &c.beta, &c.lam) != 9) {
            break;
        }
        init_curve_mont(&c);
        curves[ncurves++] = c;
    }
    fclose(fc);

    FILE *fo = fopen(argv[2], "w");
    if (!fo) { perror("fopen out"); return 1; }
    fprintf(fo, "bits\tdb\tarm\tcurve\ttarget\tadds\twall_ns\tcpu_ns\tload1m\tdps\tescapes\tcapped\tverified\tn_rec\n");

    DPTable tbl;
    dp_init(&tbl, DP_SLOTS_INIT);

    const int dbs[3] = {4, 8, 16};
    uint64_t total_inst = 0, total_ver = 0;
    struct timespec camp0, camp1;
    clock_gettime(CLOCK_MONOTONIC, &camp0);

    for (int bi = 0; bi < 2; bi++) {
        int bits = (bi == 0) ? 44 : 48;
        for (int di = 0; di < 3; di++) {
            int db = dbs[di];
            uint32_t max_dps = 0;
            uint64_t cell_adds[2] = {0, 0};
            uint64_t cell_wall[2] = {0, 0};
            uint64_t cell_cpu[2] = {0, 0};
            int pair_num = 0;

            for (int ci = 0; ci < ncurves; ci++) {
                if (curves[ci].bits != bits) continue;
                for (int ti = 0; ti < targets_per_curve; ti++) {
                    /* Interleave det & rand arms pair-by-pair, alternating order */
                    int first_arm = pair_num & 1;
                    for (int s = 0; s < 2; s++) {
                        int arm = first_arm ^ s;
                        InstOut res = run_instance(&curves[ci], db, arm, ti, &tbl);
                        double lavg = 0.5 * (res.load_before + res.load_after);
                        fprintf(fo, "%d\t%d\t%d\t%d\t%d\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\t%.3f\t%u\t%u\t%u\t%u\t%" PRIu64 "\n",
                                bits, db, arm, curves[ci].idx, ti,
                                res.adds, res.wall_ns, res.cpu_ns, lavg,
                                res.dps, res.escapes, res.capped, (unsigned)res.verified, res.n_rec);
                        cell_adds[arm] += res.adds;
                        cell_wall[arm] += res.wall_ns;
                        cell_cpu[arm] += res.cpu_ns;
                        if (res.dps > max_dps) max_dps = res.dps;
                        total_inst++;
                        total_ver += res.verified;
                        if (!res.verified) {
                            fprintf(stderr, "VERIFICATION FAILURE at bits=%d db=%d arm=%d curve=%d target=%d!\n",
                                    bits, db, arm, curves[ci].idx, ti);
                            return 2;
                        }
                    }
                    pair_num++;
                }
            }
            fflush(fo);
            fprintf(stderr, "[bits=%d DB=%2d pairs=%d] det=%.2fM/s (cpu/w=%.4f) rand=%.2fM/s (cpu/w=%.4f) max_dps=%u tbl_cap=%u\n",
                    bits, db, pair_num,
                    (double)cell_adds[0] / ((double)cell_wall[0] * 1e-3),
                    (double)cell_cpu[0] / (double)cell_wall[0],
                    (double)cell_adds[1] / ((double)cell_wall[1] * 1e-3),
                    (double)cell_cpu[1] / (double)cell_wall[1],
                    max_dps, tbl.cap);
        }
    }

    clock_gettime(CLOCK_MONOTONIC, &camp1);
    double tot_s = (double)diff_ns(camp0, camp1) * 1e-9;
    fprintf(stderr, "DONE: %" PRIu64 "/%" PRIu64 " verified in %.2f s (final DP cap=%u)\n",
            total_ver, total_inst, tot_s, tbl.cap);

    fclose(fo);
    free(tbl.slots);
    return 0;
}
