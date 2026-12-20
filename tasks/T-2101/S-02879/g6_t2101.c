#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <inttypes.h>
#include <string.h>
#include <math.h>
#include <pthread.h>

#define W_WALK 16
#define MAX_J 256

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
    // Montgomery constants for R = 2^64
    uint64_t pinv; // -p^{-1} mod 2^64
    uint64_t r2;   // R^2 mod p
    uint64_t one_m;
    uint64_t beta_m;
    uint64_t beta2_m;
} Curve;

typedef struct {
    uint64_t x; // Montgomery form during walk, or normal form
    uint64_t y;
    uint8_t inf;
} Point;

typedef struct {
    uint64_t x;
    uint64_t a;
    uint64_t b;
    uint8_t used;
} DPEntry;

typedef struct {
    DPEntry *slots;
    uint32_t cap;
    uint32_t count;
} DPTable;

static inline uint64_t splitmix64(uint64_t *state) {
    uint64_t z = (*state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static inline uint32_t jump_idx(uint64_t x_norm, int db, uint32_t j_mask) {
    uint64_t z = (x_norm >> db) + 0x9e3779b97f4a7c15ULL;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return (uint32_t)((z ^ (z >> 31)) & (uint64_t)j_mask);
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

static uint64_t compute_pinv(uint64_t p) {
    uint64_t inv = 1;
    for (int i = 0; i < 6; i++) inv *= 2ULL - p * inv;
    return -inv;
}

static inline uint64_t mont_mul(uint64_t a, uint64_t b, uint64_t p, uint64_t pinv) {
    u128 t = (u128)a * (u128)b;
    uint64_t m = (uint64_t)t * pinv;
    u128 u = t + (u128)m * (u128)p;
    uint64_t r = (uint64_t)(u >> 64);
    return (r >= p) ? (r - p) : r;
}

static inline uint64_t to_mont(uint64_t a, const Curve *C) {
    return mont_mul(a, C->r2, C->p, C->pinv);
}

static inline uint64_t from_mont(uint64_t a, const Curve *C) {
    return mont_mul(a, 1ULL, C->p, C->pinv);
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

// Canonicalize normal-form point (x, y) into G6 orbit representative and update (a, b) mod r
static inline void canon_g6(const Curve *C, uint64_t x, uint64_t y, uint64_t *a, uint64_t *b, uint64_t *ox, uint64_t *oy) {
    uint64_t p = C->p, r = C->r;
    uint64_t x1 = mod_mul(x, C->beta, p);
    uint64_t x2 = mod_mul(x, C->beta2, p);
    uint64_t xm = x;
    int kphi = 0;
    if (x1 < xm) { xm = x1; kphi = 1; }
    if (x2 < xm) { xm = x2; kphi = 2; }

    uint64_t ny = (y == 0) ? 0 : (p - y);
    int neg = 0;
    uint64_t ym = y;
    if (ny < ym) { ym = ny; neg = 1; }

    uint64_t mul = 1;
    if (kphi == 1) mul = C->lam;
    else if (kphi == 2) mul = C->lam2;
    if (neg) mul = (mul == 0) ? 0 : (r - mul);

    if (mul != 1) {
        *a = mod_mul(*a, mul, r);
        *b = mod_mul(*b, mul, r);
    }
    *ox = xm;
    *oy = ym;
}

static void dp_init(DPTable *t, uint32_t cap) {
    t->cap = cap;
    t->count = 0;
    t->slots = (DPEntry *)calloc(cap, sizeof(DPEntry));
}

static void dp_free(DPTable *t) {
    free(t->slots);
}

static void dp_clear(DPTable *t) {
    memset(t->slots, 0, t->cap * sizeof(DPEntry));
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
    DPEntry *os = t->slots;
    uint32_t nc = oc * 2;
    uint32_t mask = nc - 1;
    DPEntry *ns = (DPEntry *)calloc(nc, sizeof(DPEntry));
    for (uint32_t i = 0; i < oc; i++) {
        if (os[i].used) {
            uint32_t pos = dp_hash(os[i].x, mask);
            while (ns[pos].used) pos = (pos + 1) & mask;
            ns[pos] = os[i];
        }
    }
    free(os);
    t->slots = ns;
    t->cap = nc;
}

static inline int dp_lookup_or_insert(DPTable *t, uint64_t x, uint64_t a, uint64_t b, uint64_t *a0, uint64_t *b0) {
    if (t->count * 2 >= t->cap) dp_grow(t);
    uint32_t mask = t->cap - 1;
    uint32_t pos = dp_hash(x, mask);
    while (t->slots[pos].used) {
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
    t->slots[pos].used = 1;
    t->count++;
    return 0;
}

static Point spawn_walker(uint64_t *st, const Curve *C, Point P, Point Q, uint64_t *oa, uint64_t *ob) {
    while (1) {
        uint64_t a = splitmix64(st) % C->r;
        uint64_t b = splitmix64(st) % C->r;
        Point R = ec_add_norm(ec_mul_norm(a, P, C->p), ec_mul_norm(b, Q, C->p), C->p);
        if (!R.inf) {
            uint64_t cx, cy;
            canon_g6(C, R.x, R.y, &a, &b, &cx, &cy);
            *oa = a;
            *ob = b;
            Point CR = {cx, cy, 0};
            return CR;
        }
    }
}

typedef struct {
    uint64_t adds;
    uint32_t lag2;
    uint32_t capped;
    uint32_t spawns;
    uint8_t solved;
    uint8_t verified;
    uint16_t pad;
} RunRes;

static const int J_LIST[3] = {16, 64, 256};
static const int DB_LIST[3] = {7, 10, 13};
static const int CAP_MULTS[5] = {1, 2, 4, 8, 32};

static RunRes run_instance(const Curve *C, int J, int db, int cap_mult, int target_idx, DPTable *tbl) {
    uint64_t p = C->p, r = C->r, pinv = C->pinv;
    Point P = {C->Px, C->Py, 0};
    uint32_t j_mask = (uint32_t)(J - 1);
    uint64_t dp_mask = (1ULL << db) - 1ULL;
    uint32_t cap = (uint32_t)cap_mult << db;
    uint64_t max_adds = (uint64_t)llround(40.0 * sqrt((double)r / 6.0));

    // Paired seed across all 5 cap multiples for fixed (curve, target, J, db)!
    uint64_t st = ((uint64_t)C->idx << 40) ^ ((uint64_t)target_idx << 24) ^
                  ((uint64_t)J << 12) ^ ((uint64_t)db << 4) ^ 0x5432313031ULL;

    // Derive target scalar n_true independent of (J, db, cap) so same 200 targets across all 45 cells!
    uint64_t tst = ((uint64_t)C->idx << 32) ^ ((uint64_t)target_idx) ^ 0x473654415247ULL;
    uint64_t n_true = (splitmix64(&tst) % (r - 1)) + 1ULL;
    Point Q = ec_mul_norm(n_true, P, p);

    // Jump table R[0..J-1] stored in Montgomery form (and normal form for fallback)
    uint64_t ia[MAX_J], ib[MAX_J];
    Point Rn[MAX_J], Rm[MAX_J];
    for (int i = 0; i < J; i++) {
        Rn[i] = spawn_walker(&st, C, P, Q, &ia[i], &ib[i]);
        Rm[i].x = to_mont(Rn[i].x, C);
        Rm[i].y = to_mont(Rn[i].y, C);
        Rm[i].inf = 0;
    }

    // W=16 lockstep walkers: store normal (xn, yn) + Montgomery (xm, ym)
    uint64_t xn[W_WALK], yn[W_WALK], xm[W_WALK], ym[W_WALK];
    uint64_t alpha[W_WALK], beta[W_WALK];
    uint64_t hist[W_WALK][4];
    int hpos[W_WALK];
    uint32_t since_dp[W_WALK];
    for (int w = 0; w < W_WALK; w++) {
        Point X0 = spawn_walker(&st, C, P, Q, &alpha[w], &beta[w]);
        xn[w] = X0.x; yn[w] = X0.y;
        xm[w] = to_mont(X0.x, C); ym[w] = to_mont(X0.y, C);
        hist[w][0] = X0.x; hist[w][1] = UINT64_MAX; hist[w][2] = UINT64_MAX; hist[w][3] = UINT64_MAX;
        hpos[w] = 0;
        since_dp[w] = 0;
    }

    dp_clear(tbl);
    uint64_t adds = 0;
    uint32_t lag2 = 0, capped = 0, spawns = W_WALK;

    uint32_t idxs[W_WALK];
    uint64_t dx[W_WALK], dy[W_WALK], pref[W_WALK];
    uint8_t special[W_WALK];

    while (adds < max_adds) {
        // 1. Choose jump index and prepare batch denominators dx[w] = R[idx].x - X[w].x (Montgomery)
        uint64_t acc = C->one_m;
        for (int w = 0; w < W_WALK; w++) {
            uint32_t idx = jump_idx(xn[w], db, j_mask);
            idxs[w] = idx;
            uint64_t d = mod_sub(Rm[idx].x, xm[w], p);
            if (d == 0) {
                special[w] = 1;
                dx[w] = C->one_m;
            } else {
                special[w] = 0;
                dx[w] = d;
                dy[w] = mod_sub(Rm[idx].y, ym[w], p);
            }
            pref[w] = acc;
            acc = mont_mul(acc, dx[w], p, pinv);
        }

        // 2. Single modular inverse for all 16 walkers!
        // acc is in Montgomery form: acc = prod * R mod p
        // mod_inv(acc, p) = prod^{-1} * R^{-1} mod p -> multiply by R^2 (= mont_mul(..., r2) twice? No: to_mont(mod_inv(from_mont(acc)))!)
        uint64_t acc_norm = from_mont(acc, C);
        uint64_t inv_all = to_mont(mod_inv(acc_norm, p), C);

        // 3. Unwind batch inverse and complete additions + canonicalization + DP/cap checks
        for (int w = W_WALK - 1; w >= 0; w--) {
            uint64_t inv_dx = mont_mul(inv_all, pref[w], p, pinv);
            inv_all = mont_mul(inv_all, dx[w], p, pinv);

            uint32_t idx = idxs[w];
            uint64_t na = mod_add(alpha[w], ia[idx], r);
            uint64_t nb = mod_add(beta[w], ib[idx], r);
            uint64_t nx_norm = 0, ny_norm = 0;
            uint8_t is_inf = 0;

            if (special[w]) {
                Point curP = {xn[w], yn[w], 0};
                Point sumP = ec_add_norm(curP, Rn[idx], p);
                if (sumP.inf) is_inf = 1;
                else { nx_norm = sumP.x; ny_norm = sumP.y; }
            } else {
                uint64_t lam = mont_mul(dy[w], inv_dx, p, pinv);
                uint64_t lam2 = mont_mul(lam, lam, p, pinv);
                uint64_t x3m = mod_sub(mod_sub(lam2, xm[w], p), Rm[idx].x, p);
                uint64_t y3m = mod_sub(mont_mul(lam, mod_sub(xm[w], x3m, p), p, pinv), ym[w], p);
                nx_norm = from_mont(x3m, C);
                ny_norm = from_mont(y3m, C);
            }

            adds++;
            if (is_inf) {
                spawns++;
                Point X0 = spawn_walker(&st, C, P, Q, &alpha[w], &beta[w]);
                xn[w] = X0.x; yn[w] = X0.y;
                xm[w] = to_mont(X0.x, C); ym[w] = to_mont(X0.y, C);
                hist[w][0] = X0.x; hist[w][1] = UINT64_MAX; hist[w][2] = UINT64_MAX; hist[w][3] = UINT64_MAX;
                hpos[w] = 0;
                since_dp[w] = 0;
                continue;
            }

            uint64_t cx, cy;
            canon_g6(C, nx_norm, ny_norm, &na, &nb, &cx, &cy);

            // Check cycle-escape window ESCW=4 (lags 1..4) -> escape via index+1
            int hit_win = (cx == hist[w][0] || cx == hist[w][1] || cx == hist[w][2] || cx == hist[w][3]);
            if (hit_win) {
                if (cx == hist[w][(hpos[w] + 3) & 3]) lag2++;
                uint32_t idx2 = (idx + 1U) & j_mask;
                Point curP = {xn[w], yn[w], 0};
                Point escP = ec_add_norm(curP, Rn[idx2], p);
                na = mod_add(alpha[w], ia[idx2], r);
                nb = mod_add(beta[w], ib[idx2], r);
                if (escP.inf) {
                    spawns++;
                    Point X0 = spawn_walker(&st, C, P, Q, &alpha[w], &beta[w]);
                    xn[w] = X0.x; yn[w] = X0.y;
                    xm[w] = to_mont(X0.x, C); ym[w] = to_mont(X0.y, C);
                    hist[w][0] = X0.x; hist[w][1] = UINT64_MAX; hist[w][2] = UINT64_MAX; hist[w][3] = UINT64_MAX;
                    hpos[w] = 0;
                    since_dp[w] = 0;
                    continue;
                }
                canon_g6(C, escP.x, escP.y, &na, &nb, &cx, &cy);
            }

            hpos[w] = (hpos[w] + 1) & 3;
            hist[w][hpos[w]] = cx;
            xn[w] = cx; yn[w] = cy;
            xm[w] = to_mont(cx, C); ym[w] = to_mont(cy, C);
            alpha[w] = na; beta[w] = nb;
            since_dp[w]++;

            if ((cx & dp_mask) == 0ULL) {
                since_dp[w] = 0;
                uint64_t a0, b0;
                if (dp_lookup_or_insert(tbl, cx, na, nb, &a0, &b0)) {
                    uint64_t da = mod_sub(na, a0, r);
                    uint64_t db_diff = mod_sub(nb, b0, r);
                    if (db_diff != 0ULL) {
                        uint64_t neg_da = (da == 0ULL) ? 0ULL : (r - da);
                        uint64_t n_rec = mod_mul(neg_da, mod_inv(db_diff, r), r);
                        Point Qchk = ec_mul_norm(n_rec, P, p);
                        uint8_t ok = (!Qchk.inf && Qchk.x == Q.x && Qchk.y == Q.y && n_rec == n_true) ? 1 : 0;
                        RunRes res = {adds, lag2, capped, spawns, 1, ok, 0};
                        return res;
                    } else {
                        spawns++;
                        Point X0 = spawn_walker(&st, C, P, Q, &alpha[w], &beta[w]);
                        xn[w] = X0.x; yn[w] = X0.y;
                        xm[w] = to_mont(X0.x, C); ym[w] = to_mont(X0.y, C);
                        hist[w][0] = X0.x; hist[w][1] = UINT64_MAX; hist[w][2] = UINT64_MAX; hist[w][3] = UINT64_MAX;
                        hpos[w] = 0;
                        since_dp[w] = 0;
                    }
                }
            } else if (since_dp[w] >= cap) {
                capped++;
                spawns++;
                Point X0 = spawn_walker(&st, C, P, Q, &alpha[w], &beta[w]);
                xn[w] = X0.x; yn[w] = X0.y;
                xm[w] = to_mont(X0.x, C); ym[w] = to_mont(X0.y, C);
                hist[w][0] = X0.x; hist[w][1] = UINT64_MAX; hist[w][2] = UINT64_MAX; hist[w][3] = UINT64_MAX;
                hpos[w] = 0;
                since_dp[w] = 0;
            }
        }
    }

    RunRes res = {adds, lag2, capped, spawns, 0, 1, 0};
    return res;
}

typedef struct {
    Curve *curves;
    int num_curves;
    int num_targets;
    RunRes *results;
    int next_job; // job = ci * num_targets + ti (200 jobs total across 12 threads!)
    pthread_mutex_t mu;
} WorkQ;

static void *worker_fn(void *arg) {
    WorkQ *wq = (WorkQ *)arg;
    DPTable tbl;
    dp_init(&tbl, 32768);
    int total_jobs = wq->num_curves * wq->num_targets;
    while (1) {
        pthread_mutex_lock(&wq->mu);
        int job = wq->next_job++;
        pthread_mutex_unlock(&wq->mu);
        if (job >= total_jobs) break;

        int ci = job / wq->num_targets;
        int ti = job % wq->num_targets;
        const Curve *C = &wq->curves[ci];
        for (int ji = 0; ji < 3; ji++) {
            for (int di = 0; di < 3; di++) {
                for (int mi = 0; mi < 5; mi++) {
                    size_t off = ((((size_t)ji * 3 + di) * 5 + mi) * wq->num_curves + ci) * wq->num_targets + ti;
                    wq->results[off] = run_instance(C, J_LIST[ji], DB_LIST[di], CAP_MULTS[mi], ti, &tbl);
                }
            }
        }
    }
    dp_free(&tbl);
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 5) {
        fprintf(stderr, "Usage: %s curves40.txt num_targets num_threads out.bin\n", argv[0]);
        return 1;
    }
    const char *cpath = argv[1];
    int num_targets = atoi(argv[2]);
    int num_threads = atoi(argv[3]);
    const char *opath = argv[4];

    FILE *f = fopen(cpath, "r");
    Curve curves[32];
    int nc = 0;
    while (fscanf(f, "%d %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64,
                  &curves[nc].idx, &curves[nc].p, &curves[nc].b, &curves[nc].r,
                  &curves[nc].Px, &curves[nc].Py, &curves[nc].beta, &curves[nc].lam) == 8) {
        Curve *C = &curves[nc];
        C->beta2 = mod_mul(C->beta, C->beta, C->p);
        C->lam2 = mod_mul(C->lam, C->lam, C->r);
        C->pinv = compute_pinv(C->p);
        u128 r1 = ((u128)1 << 64) % C->p;
        C->one_m = (uint64_t)r1;
        C->r2 = (uint64_t)((r1 * r1) % C->p);
        C->beta_m = to_mont(C->beta, C);
        C->beta2_m = to_mont(C->beta2, C);
        nc++;
    }
    fclose(f);

    size_t total = (size_t)3 * 3 * 5 * nc * num_targets;
    RunRes *results = (RunRes *)calloc(total, sizeof(RunRes));
    WorkQ wq = {curves, nc, num_targets, results, 0, PTHREAD_MUTEX_INITIALIZER};

    pthread_t *th = (pthread_t *)malloc(num_threads * sizeof(pthread_t));
    for (int t = 0; t < num_threads; t++) pthread_create(&th[t], NULL, worker_fn, &wq);
    for (int t = 0; t < num_threads; t++) pthread_join(th[t], NULL);

    size_t solved = 0, bad = 0;
    for (size_t i = 0; i < total; i++) {
        if (results[i].solved) solved++;
        if (!results[i].verified) bad++;
    }
    printf("Total: %zu, Solved: %zu, Censored: %zu, Bad: %zu\n", total, solved, total - solved, bad);
    FILE *out = fopen(opath, "wb");
    fwrite(results, sizeof(RunRes), total, out);
    fclose(out);
    free(th);
    free(results);
    return bad ? 2 : 0;
}
