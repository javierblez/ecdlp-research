#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <inttypes.h>
#include <string.h>
#include <math.h>
#include <pthread.h>

#define W_JUMPS 64
#define MAX_J 16

typedef unsigned __int128 u128;
typedef __int128 i128;

typedef struct {
    uint64_t x;
    uint64_t y;
    uint8_t inf;
} Point;

typedef struct {
    int k;
    int idx;
    uint64_t p;
    uint64_t b;
    uint64_t r;
    uint64_t Px;
    uint64_t Py;
} Curve;

typedef struct {
    uint64_t x;
    uint64_t y;
    uint64_t a;
    uint64_t b;
    uint8_t used;
} DPEntry;

typedef struct {
    DPEntry *slots;
    uint32_t cap; // power of 2
    uint32_t count;
} DPTable;

static inline uint64_t splitmix64(uint64_t *state) {
    uint64_t z = (*state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static inline uint32_t jump_idx(uint64_t x, int d) {
    uint64_t z = (x >> d) + 0x9e3779b97f4a7c15ULL;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return (uint32_t)((z ^ (z >> 31)) & 63ULL);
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

static inline uint64_t mod_inv(uint64_t a, uint64_t m) {
    int64_t t = 0, newt = 1;
    int64_t r = (int64_t)m, newr = (int64_t)a;
    while (newr != 0) {
        int64_t q = r / newr;
        int64_t tmp = t - q * newt;
        t = newt;
        newt = tmp;
        tmp = r - q * newr;
        r = newr;
        newr = tmp;
    }
    if (t < 0) t += (int64_t)m;
    return (uint64_t)t;
}

static inline Point ec_add(Point P, Point Q, uint64_t p) {
    if (P.inf) return Q;
    if (Q.inf) return P;
    uint64_t lam;
    if (P.x == Q.x) {
        if (mod_add(P.y, Q.y, p) == 0) {
            Point O = {0, 0, 1};
            return O;
        }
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

static Point ec_mul(uint64_t k, Point P, uint64_t p) {
    Point R = {0, 0, 1};
    Point Q = P;
    while (k > 0) {
        if (k & 1ULL) R = ec_add(R, Q, p);
        Q = ec_add(Q, Q, p);
        k >>= 1;
    }
    return R;
}

static void dp_init(DPTable *t, uint32_t cap) {
    t->cap = cap;
    t->count = 0;
    t->slots = (DPEntry *)calloc(cap, sizeof(DPEntry));
}

static void dp_free(DPTable *t) {
    free(t->slots);
    t->slots = NULL;
    t->cap = 0;
    t->count = 0;
}

static void dp_clear(DPTable *t) {
    memset(t->slots, 0, t->cap * sizeof(DPEntry));
    t->count = 0;
}

static inline uint32_t dp_hash(uint64_t x, uint64_t y, uint32_t mask) {
    uint64_t h = (x << 32) ^ y;
    h ^= h >> 33;
    h *= 0xff51afd7ed558ccdULL;
    h ^= h >> 33;
    return (uint32_t)h & mask;
}

static void dp_grow(DPTable *t) {
    uint32_t old_cap = t->cap;
    DPEntry *old_slots = t->slots;
    uint32_t new_cap = old_cap * 2;
    uint32_t mask = new_cap - 1;
    DPEntry *new_slots = (DPEntry *)calloc(new_cap, sizeof(DPEntry));
    for (uint32_t i = 0; i < old_cap; i++) {
        if (old_slots[i].used) {
            uint32_t pos = dp_hash(old_slots[i].x, old_slots[i].y, mask);
            while (new_slots[pos].used) pos = (pos + 1) & mask;
            new_slots[pos] = old_slots[i];
        }
    }
    free(old_slots);
    t->slots = new_slots;
    t->cap = new_cap;
}

static inline int dp_lookup_or_insert(DPTable *t, uint64_t x, uint64_t y, uint64_t a, uint64_t b, uint64_t *a0, uint64_t *b0) {
    if (t->count * 2 >= t->cap) {
        dp_grow(t);
    }
    uint32_t mask = t->cap - 1;
    uint32_t pos = dp_hash(x, y, mask);
    while (t->slots[pos].used) {
        if (t->slots[pos].x == x && t->slots[pos].y == y) {
            *a0 = t->slots[pos].a;
            *b0 = t->slots[pos].b;
            return 1;
        }
        pos = (pos + 1) & mask;
    }
    t->slots[pos].x = x;
    t->slots[pos].y = y;
    t->slots[pos].a = a;
    t->slots[pos].b = b;
    t->slots[pos].used = 1;
    t->count++;
    return 0;
}

static Point random_point(uint64_t *st, Point P, Point Q, uint64_t p, uint64_t r, uint64_t *out_a, uint64_t *out_b) {
    while (1) {
        uint64_t a = splitmix64(st) % r;
        uint64_t b = splitmix64(st) % r;
        Point R = ec_add(ec_mul(a, P, p), ec_mul(b, Q, p), p);
        if (!R.inf) {
            *out_a = a;
            *out_b = b;
            return R;
        }
    }
}

typedef struct {
    uint32_t adds;
    uint32_t timeouts;
    uint8_t solved;
    uint8_t verified;
} RunResult;

static const int J_VALS[3] = {1, 4, 16};
static const int U_SHIFT[6] = {-4, -3, -2, -1, 0, 1};
static const double L_MULTS[7] = {0.125, 0.25, 0.5, 1.0, 2.0, 4.0, 8.0};

static RunResult run_single(
    const Curve *C,
    int J,
    int u_idx,
    int l_idx,
    int seed_idx,
    DPTable *tbl
) {
    uint64_t p = C->p, r = C->r;
    Point P = {C->Px, C->Py, 0};
    int d = (C->k / 2) + U_SHIFT[u_idx];
    uint64_t s_mask = (1ULL << d) - 1ULL;
    double sqrtr = sqrt((double)r);
    double T0 = sqrt(M_PI * (double)r / 2.0);
    uint32_t B = (uint32_t)llround(20.0 * T0);
    long long L_ll = llround(L_MULTS[l_idx] * sqrtr);
    uint32_t L = (L_ll < 1) ? 1U : (uint32_t)L_ll;

    uint64_t st = ((uint64_t)C->k << 48) ^ ((uint64_t)C->idx << 32) ^
                  ((uint64_t)J << 24) ^ ((uint64_t)u_idx << 16) ^
                  ((uint64_t)seed_idx) ^ 0x5432303831ULL;

    uint64_t n_true = (splitmix64(&st) % (r - 1)) + 1ULL;
    Point Q = ec_mul(n_true, P, p);

    uint64_t ia[W_JUMPS], ib[W_JUMPS];
    Point R[W_JUMPS];
    for (int i = 0; i < W_JUMPS; i++) {
        R[i] = random_point(&st, P, Q, p, r, &ia[i], &ib[i]);
    }

    Point X[MAX_J];
    uint64_t alpha[MAX_J], beta[MAX_J];
    uint32_t since_dp[MAX_J];
    for (int w = 0; w < J; w++) {
        X[w] = random_point(&st, P, Q, p, r, &alpha[w], &beta[w]);
        since_dp[w] = 0;
    }

    dp_clear(tbl);
    uint32_t timeouts = 0;

    for (uint32_t adds = 1; adds <= B; adds++) {
        int w = (int)((adds - 1U) % (uint32_t)J);
        uint32_t idx = jump_idx(X[w].x, d);
        X[w] = ec_add(X[w], R[idx], p);
        alpha[w] = mod_add(alpha[w], ia[idx], r);
        beta[w] = mod_add(beta[w], ib[idx], r);
        since_dp[w]++;

        if (X[w].inf) {
            X[w] = random_point(&st, P, Q, p, r, &alpha[w], &beta[w]);
            since_dp[w] = 0;
            continue;
        }

        if ((X[w].x & s_mask) == 0ULL) {
            since_dp[w] = 0;
            uint64_t a0, b0;
            if (dp_lookup_or_insert(tbl, X[w].x, X[w].y, alpha[w], beta[w], &a0, &b0)) {
                uint64_t da = mod_sub(alpha[w], a0, r);
                uint64_t db = mod_sub(beta[w], b0, r);
                if (db != 0ULL) {
                    uint64_t neg_da = (da == 0ULL) ? 0ULL : (r - da);
                    uint64_t n_rec = mod_mul(neg_da, mod_inv(db, r), r);
                    Point Qchk = ec_mul(n_rec, P, p);
                    uint8_t ok = (!Qchk.inf && Qchk.x == Q.x && Qchk.y == Q.y && n_rec == n_true) ? 1 : 0;
                    RunResult res = {adds, timeouts, 1, ok};
                    return res;
                } else {
                    X[w] = random_point(&st, P, Q, p, r, &alpha[w], &beta[w]);
                    since_dp[w] = 0;
                }
            }
        } else if (since_dp[w] >= L) {
            timeouts++;
            X[w] = random_point(&st, P, Q, p, r, &alpha[w], &beta[w]);
            since_dp[w] = 0;
        }
    }

    RunResult res = {B, timeouts, 0, 1};
    return res;
}

typedef struct {
    Curve *curves;
    int num_curves;
    int num_u;
    int num_seeds;
    RunResult *results;
    int next_curve;
    pthread_mutex_t mu;
} WorkQueue;

static void *worker_fn(void *arg) {
    WorkQueue *wq = (WorkQueue *)arg;
    DPTable tbl;
    dp_init(&tbl, 4096);
    while (1) {
        pthread_mutex_lock(&wq->mu);
        int ci = wq->next_curve++;
        pthread_mutex_unlock(&wq->mu);
        if (ci >= wq->num_curves) break;

        const Curve *C = &wq->curves[ci];
        for (int ji = 0; ji < 3; ji++) {
            int J = J_VALS[ji];
            for (int ui = 0; ui < wq->num_u; ui++) {
                for (int li = 0; li < 7; li++) {
                    for (int si = 0; si < wq->num_seeds; si++) {
                        size_t offset = ((((size_t)ci * 3 + ji) * wq->num_u + ui) * 7 + li) * wq->num_seeds + si;
                        wq->results[offset] = run_single(C, J, ui, li, si, &tbl);
                    }
                }
            }
        }
        fprintf(stderr, "Done curve %d/%d (k=%d, idx=%d)\n", ci + 1, wq->num_curves, C->k, C->idx);
    }
    dp_free(&tbl);
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 6) {
        fprintf(stderr, "Usage: %s curves.txt num_u num_seeds num_threads out.bin\n", argv[0]);
        return 1;
    }
    const char *curves_path = argv[1];
    int num_u = atoi(argv[2]);
    int num_seeds = atoi(argv[3]);
    int num_threads = atoi(argv[4]);
    const char *out_path = argv[5];

    FILE *f = fopen(curves_path, "r");
    if (!f) { perror("fopen curves"); return 1; }
    Curve curves[256];
    int num_curves = 0;
    while (fscanf(f, "%d %d %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64,
                  &curves[num_curves].k, &curves[num_curves].idx,
                  &curves[num_curves].p, &curves[num_curves].b,
                  &curves[num_curves].r, &curves[num_curves].Px,
                  &curves[num_curves].Py) == 7) {
        num_curves++;
    }
    fclose(f);

    size_t total = (size_t)num_curves * 3 * num_u * 7 * num_seeds;
    RunResult *results = (RunResult *)calloc(total, sizeof(RunResult));

    WorkQueue wq;
    wq.curves = curves;
    wq.num_curves = num_curves;
    wq.num_u = num_u;
    wq.num_seeds = num_seeds;
    wq.results = results;
    wq.next_curve = 0;
    pthread_mutex_init(&wq.mu, NULL);

    pthread_t *threads = (pthread_t *)malloc(num_threads * sizeof(pthread_t));
    for (int t = 0; t < num_threads; t++) {
        pthread_create(&threads[t], NULL, worker_fn, &wq);
    }
    for (int t = 0; t < num_threads; t++) {
        pthread_join(threads[t], NULL);
    }

    size_t solved = 0, bad = 0;
    for (size_t i = 0; i < total; i++) {
        if (results[i].solved) solved++;
        if (!results[i].verified) bad++;
    }
    printf("Total runs: %zu, Solved: %zu, Censored: %zu, Verification failures: %zu\n",
           total, solved, total - solved, bad);

    FILE *out = fopen(out_path, "wb");
    if (!out) { perror("fopen out"); return 1; }
    fwrite(results, sizeof(RunResult), total, out);
    fclose(out);

    free(threads);
    free(results);
    return (bad == 0) ? 0 : 2;
}
