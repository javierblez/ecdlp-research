/*
 * g6_t2312.c — Multi-threaded 64-bit Montgomery G6 benchmark for T-2312.
 * Tests whether jump tables with planted exact consecutive-index closures
 * (sum ca = sum cb = 0 mod r for L in {2,3,4,6}, closure count C in {0,1,4})
 * cause an index+1 escape cost penalty relative to a paired random-escape control.
 *
 * Build: gcc -O3 -march=native -pthread -o g6_t2312 g6_t2312.c -lm
 * Run:   ./g6_t2312 curves_t2312.txt rows_t2312.tsv [threads=12]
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

#define W_WALK 16
#define J_SIZE 32
#define J_MASK 31U
#define DB_BITS 8
#define DP_MASK ((1ULL << DB_BITS) - 1ULL)
#define TRAIL_CAP (16U << DB_BITS) /* 4096 */
#define NUM_CONDS 9
#define TBLS_PER_COND 2
#define STARTS_PER_TBL 3
#define TARGETS_PER_START 3
#define NUM_CAMPS 2

static const int COND_L[NUM_CONDS] = {0, 2, 2, 3, 3, 4, 4, 6, 6};
static const int COND_C[NUM_CONDS] = {0, 1, 4, 1, 4, 1, 4, 1, 4};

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

static inline uint32_t jump_idx(uint64_t x_norm) {
    uint64_t z = (x_norm >> DB_BITS) + 0x9e3779b97f4a7c15ULL;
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
    if (!t->slots) { fprintf(stderr, "OOM DPTable\n"); exit(1); }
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
    return (uint32_t)k & mask;
}

static void dp_grow(DPTable *t) {
    uint32_t oc = t->cap, og = t->gen;
    DPEntry *os = t->slots;
    uint32_t nc = oc * 2, mask = nc - 1;
    DPEntry *ns = (DPEntry *)calloc(nc, sizeof(DPEntry));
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
    if (t->count * 2 >= t->cap) dp_grow(t);
    uint32_t mask = t->cap - 1, g = t->gen;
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
        if (b == 0) b = 1;
        Point R = ec_add_norm(ec_mul_norm(a, P, C->p), ec_mul_norm(b, Q, C->p), C->p);
        if (!R.inf) {
            uint64_t xm0 = to_mont_p(R.x, C), ym0 = to_mont_p(R.y, C);
            uint64_t am = to_mont_r(a, C), bm = to_mont_r(b, C);
            canon_g6_mont(C, xm0, ym0, &am, &bm, ocx, oxm, oym);
            *oam = am; *obm = bm;
            return;
        }
    }
}

typedef struct {
    uint64_t adds;
    uint32_t escapes;
    uint32_t reclosures;
    uint32_t capped;
    uint8_t solved;
    uint8_t verified;
} ArmRes;

static ArmRes run_arm(
    const Curve *C, Point P, Point Q, uint64_t n_true,
    const uint64_t ca[J_SIZE], const uint64_t cb[J_SIZE],
    uint64_t start_seed, int arm, DPTable *tbl
) {
    uint64_t p = C->p, r = C->r, pinv = C->pinv;

    /* Precompute jump points R[i] = [ca[i]]P + [cb[i]]Q (NOTE: NOT canonicalized to keep exact signed sum = O!) */
    uint64_t ia_m[J_SIZE], ib_m[J_SIZE];
    uint64_t Rxm[J_SIZE], Rym[J_SIZE], Rxn[J_SIZE], Ryn[J_SIZE];
    for (int i = 0; i < J_SIZE; i++) {
        Point Ri = ec_add_norm(ec_mul_norm(ca[i], P, p), ec_mul_norm(cb[i], Q, p), p);
        Rxn[i] = Ri.x; Ryn[i] = Ri.y;
        Rxm[i] = to_mont_p(Ri.x, C); Rym[i] = to_mont_p(Ri.y, C);
        ia_m[i] = to_mont_r(ca[i], C); ib_m[i] = to_mont_r(cb[i], C);
    }

    uint64_t st = start_seed;
    uint64_t xn[W_WALK], xm[W_WALK], ym[W_WALK];
    uint64_t alpha_m[W_WALK], beta_m[W_WALK];
    uint64_t hist[W_WALK][4];
    int hpos[W_WALK];
    uint32_t since_dp[W_WALK];
    uint64_t walk_rng[W_WALK];

    for (int w = 0; w < W_WALK; w++) {
        spawn_walker(&st, C, P, Q, &xn[w], &xm[w], &ym[w], &alpha_m[w], &beta_m[w]);
        hist[w][0] = xn[w]; hist[w][1] = UINT64_MAX; hist[w][2] = UINT64_MAX; hist[w][3] = UINT64_MAX;
        hpos[w] = 0;
        since_dp[w] = 0;
        walk_rng[w] = splitmix64(&st) ^ ((uint64_t)w * 0xBF58476D1CE4E5B9ULL);
    }

    dp_clear(tbl);
    uint64_t adds = 0;
    uint32_t escapes = 0, reclosures = 0, capped = 0;
    uint64_t n_rec = 0;
    uint8_t solved = 0;

    uint32_t idxs[W_WALK];
    uint64_t dx[W_WALK], dy[W_WALK], pref[W_WALK];
    uint8_t special[W_WALK];

    while (!solved) {
        uint64_t acc = C->one_m;
        for (int w = 0; w < W_WALK; w++) {
            uint32_t idx = jump_idx(xn[w]);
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

        uint64_t inv_all = to_mont_p(mod_inv(from_mont_p(acc, C), p), C);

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
                hpos[w] = 0; since_dp[w] = 0;
                continue;
            }

            uint64_t cx, nxm, nym;
            canon_g6_mont(C, x3m, y3m, &na_m, &nb_m, &cx, &nxm, &nym);

            /* ESCW = 4 cycle check */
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
                    hpos[w] = 0; since_dp[w] = 0;
                    continue;
                }
                canon_g6_mont(C, to_mont_p(escP.x, C), to_mont_p(escP.y, C), &na_m, &nb_m, &cx, &nxm, &nym);
                if (cx == hist[w][0] || cx == hist[w][1] || cx == hist[w][2] || cx == hist[w][3]) {
                    reclosures++;
                }
            }

            hpos[w] = (hpos[w] + 1) & 3;
            hist[w][hpos[w]] = cx;
            xn[w] = cx; xm[w] = nxm; ym[w] = nym;
            alpha_m[w] = na_m; beta_m[w] = nb_m;
            since_dp[w]++;

            if ((cx & DP_MASK) == 0ULL) {
                since_dp[w] = 0;
                uint64_t a0_m, b0_m;
                if (dp_lookup_or_insert(tbl, cx, na_m, nb_m, &a0_m, &b0_m)) {
                    uint64_t da = mod_sub(na_m, a0_m, r);
                    uint64_t db_diff = mod_sub(nb_m, b0_m, r);
                    if (db_diff != 0ULL) {
                        uint64_t neg_da = (da == 0ULL) ? 0ULL : (r - da);
                        n_rec = mod_mul(neg_da, mod_inv(db_diff, r), r);
                        solved = 1;
                        break;
                    } else {
                        spawn_walker(&st, C, P, Q, &xn[w], &xm[w], &ym[w], &alpha_m[w], &beta_m[w]);
                        hist[w][0] = xn[w]; hist[w][1] = UINT64_MAX; hist[w][2] = UINT64_MAX; hist[w][3] = UINT64_MAX;
                        hpos[w] = 0; since_dp[w] = 0;
                    }
                }
            } else if (since_dp[w] >= TRAIL_CAP) {
                capped++;
                spawn_walker(&st, C, P, Q, &xn[w], &xm[w], &ym[w], &alpha_m[w], &beta_m[w]);
                hist[w][0] = xn[w]; hist[w][1] = UINT64_MAX; hist[w][2] = UINT64_MAX; hist[w][3] = UINT64_MAX;
                hpos[w] = 0; since_dp[w] = 0;
            }
        }
    }

    Point Qchk = ec_mul_norm(n_rec, P, p);
    uint8_t ok = (solved && !Qchk.inf && Qchk.x == Q.x && Qchk.y == Q.y && n_rec == n_true) ? 1 : 0;
    ArmRes res = {adds, escapes, reclosures, capped, solved, ok};
    return res;
}

/* Build jump table with C disjoint planted exact closures of length L (sum ca = sum cb = 0 mod r) */
static int build_table(const Curve *C, int cond, int tbl_rep, uint64_t ca[J_SIZE], uint64_t cb[J_SIZE]) {
    uint64_t r = C->r;
    int L = COND_L[cond];
    int nC = COND_C[cond];
    uint64_t st = ((uint64_t)C->idx << 40) ^ ((uint64_t)cond << 24) ^ ((uint64_t)tbl_rep << 8) ^ 0x5432333132ULL;

    for (int i = 0; i < J_SIZE; i++) {
        do {
            ca[i] = splitmix64(&st) % r;
            cb[i] = splitmix64(&st) % r;
        } while (ca[i] == 0 && cb[i] == 0);
    }

    for (int m = 0; m < nC; m++) {
        int s = 8 * m;
        while (1) {
            uint64_t sa = 0, sb = 0;
            for (int t = 0; t < L - 1; t++) {
                sa = mod_add(sa, ca[s + t], r);
                sb = mod_add(sb, cb[s + t], r);
            }
            uint64_t la = (sa == 0) ? 0 : (r - sa);
            uint64_t lb = (sb == 0) ? 0 : (r - sb);
            if (la != 0 || lb != 0) {
                ca[s + L - 1] = la;
                cb[s + L - 1] = lb;
                break;
            }
            ca[s + L - 2] = (splitmix64(&st) % (r - 1)) + 1ULL;
        }
    }

    /* Verify every planted closure satisfies sum(ca) == sum(cb) == 0 mod r */
    int ok = 1;
    for (int m = 0; m < nC; m++) {
        int s = 8 * m;
        uint64_t sa = 0, sb = 0;
        for (int t = 0; t < L; t++) {
            sa = mod_add(sa, ca[s + t], r);
            sb = mod_add(sb, cb[s + t], r);
        }
        if (sa != 0 || sb != 0) ok = 0;
    }
    return ok;
}

typedef struct {
    int camp, curve, cond, L, C, tbl_rep, start, target;
    uint64_t adds_i1, adds_rnd;
    uint32_t esc_i1, esc_rnd, reclose_i1, cap_i1, cap_rnd;
    uint8_t closure_ok, ver_ok;
} PairRow;

typedef struct {
    Curve *curves;
    int ncurves;
    PairRow *rows;
    int total_tables; /* ncurves * NUM_CONDS * TBLS_PER_COND = 360 */
    int next_tbl;
    pthread_mutex_t mu;
} WorkQ;

static void *worker_fn(void *arg) {
    WorkQ *wq = (WorkQ *)arg;
    DPTable tbl;
    dp_init(&tbl, 1U << 15);

    while (1) {
        pthread_mutex_lock(&wq->mu);
        int tidx = wq->next_tbl++;
        pthread_mutex_unlock(&wq->mu);
        if (tidx >= wq->total_tables) break;

        int ci = tidx / (NUM_CONDS * TBLS_PER_COND);
        int rem = tidx % (NUM_CONDS * TBLS_PER_COND);
        int cond = rem / TBLS_PER_COND;
        int trep = rem % TBLS_PER_COND;
        const Curve *C = &wq->curves[ci];
        Point P = {C->Px, C->Py, 0};

        uint64_t ca[J_SIZE], cb[J_SIZE];
        int cl_ok = build_table(C, cond, trep, ca, cb);

        int base_row = tidx * (NUM_CAMPS * STARTS_PER_TBL * TARGETS_PER_START);
        int off = 0;
        for (int camp = 0; camp < NUM_CAMPS; camp++) {
            for (int si = 0; si < STARTS_PER_TBL; si++) {
                uint64_t start_seed = ((uint64_t)camp << 56) ^ ((uint64_t)ci << 40) ^
                                      ((uint64_t)cond << 28) ^ ((uint64_t)trep << 20) ^
                                      ((uint64_t)si << 8) ^ 0x5354415254ULL;
                for (int ti = 0; ti < TARGETS_PER_START; ti++) {
                    uint64_t tst = ((uint64_t)camp << 56) ^ ((uint64_t)ci << 40) ^
                                   ((uint64_t)cond << 28) ^ ((uint64_t)trep << 20) ^
                                   ((uint64_t)si << 12) ^ ((uint64_t)ti) ^ 0x544152474554ULL;
                    uint64_t n_true = (splitmix64(&tst) % (C->r - 1)) + 1ULL;
                    Point Q = ec_mul_norm(n_true, P, C->p);

                    ArmRes r0 = run_arm(C, P, Q, n_true, ca, cb, start_seed, 0, &tbl);
                    ArmRes r1 = run_arm(C, P, Q, n_true, ca, cb, start_seed, 1, &tbl);

                    PairRow row;
                    row.camp = camp;
                    row.curve = ci;
                    row.cond = cond;
                    row.L = COND_L[cond];
                    row.C = COND_C[cond];
                    row.tbl_rep = trep;
                    row.start = si;
                    row.target = ti;
                    row.adds_i1 = r0.adds;
                    row.adds_rnd = r1.adds;
                    row.esc_i1 = r0.escapes;
                    row.esc_rnd = r1.escapes;
                    row.reclose_i1 = r0.reclosures;
                    row.cap_i1 = r0.capped;
                    row.cap_rnd = r1.capped;
                    row.closure_ok = (uint8_t)cl_ok;
                    row.ver_ok = (r0.verified && r1.verified) ? 1 : 0;
                    wq->rows[base_row + off] = row;
                    off++;
                }
            }
        }
    }
    free(tbl.slots);
    return NULL;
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
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage: %s curves.txt out.tsv [threads=12]\n", argv[0]);
        return 1;
    }
    int nthreads = (argc >= 4) ? atoi(argv[3]) : 12;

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

    int total_tables = ncurves * NUM_CONDS * TBLS_PER_COND;
    int total_rows = total_tables * NUM_CAMPS * STARTS_PER_TBL * TARGETS_PER_START;
    PairRow *rows = (PairRow *)calloc((size_t)total_rows, sizeof(PairRow));
    WorkQ wq = {curves, ncurves, rows, total_tables, 0, PTHREAD_MUTEX_INITIALIZER};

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
    fprintf(fo, "camp\tcurve\tcond\tL\tC\ttbl\tstart\ttarget\tadds_i1\tadds_rnd\tesc_i1\tesc_rnd\treclose_i1\tcap_i1\tcap_rnd\tcl_ok\tver_ok\n");
    int ver_all = 0, cl_all = 0;
    for (int i = 0; i < total_rows; i++) {
        PairRow *r = &rows[i];
        ver_all += r->ver_ok;
        cl_all += r->closure_ok;
        fprintf(fo, "%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%" PRIu64 "\t%" PRIu64 "\t%u\t%u\t%u\t%u\t%u\t%u\t%u\n",
                r->camp, r->curve, r->cond, r->L, r->C, r->tbl_rep, r->start, r->target,
                r->adds_i1, r->adds_rnd, r->esc_i1, r->esc_rnd, r->reclose_i1, r->cap_i1, r->cap_rnd,
                (unsigned)r->closure_ok, (unsigned)r->ver_ok);
    }
    fclose(fo);
    free(rows);

    fprintf(stderr, "DONE T-2312: %d/%d pairs verified (%d solves), cl_ok=%d/%d, wall=%.2fs\n",
            ver_all, total_rows, ver_all * 2, cl_all, total_rows, elapsed);
    return (ver_all == total_rows && cl_all == total_rows) ? 0 : 2;
}
