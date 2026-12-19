#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
#include <time.h>

#define W_TAB 64
#define MAX_J 16
#define BATCH_MAX 40

typedef struct {
    int k, cid;
    uint32_t p, a, b, r, px, py;
    uint32_t pinv, one_mont, r2, r3;
    uint64_t cap_B;
} Curve;

typedef struct {
    uint32_t x, y;
    int inf;
} Pt;

static inline uint64_t sm64_mix(uint64_t x) {
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

static inline uint64_t sm64_next(uint64_t *st) {
    *st += 0x9e3779b97f4a7c15ULL;
    return sm64_mix(*st);
}

static uint64_t make_seed(int k, int cid, int J, int T, int ui, int seed) {
    uint64_t h = 0x543230393947454DULL;
    h = sm64_mix(h ^ (uint64_t)k);
    h = sm64_mix(h ^ ((uint64_t)cid * 0x9e3779b97f4a7c15ULL));
    h = sm64_mix(h ^ ((uint64_t)J   * 0xbf58476d1ce4e5b9ULL));
    h = sm64_mix(h ^ ((uint64_t)T   * 0x94d049bb133111ebULL));
    h = sm64_mix(h ^ ((uint64_t)ui  * 0x517cc1b727220a95ULL));
    h = sm64_mix(h ^ (uint64_t)seed);
    return h;
}

static inline uint32_t addmod(uint32_t a, uint32_t b, uint32_t p) {
    uint64_t s = (uint64_t)a + b;
    return s >= p ? (uint32_t)(s - p) : (uint32_t)s;
}

static inline uint32_t submod(uint32_t a, uint32_t b, uint32_t p) {
    return a >= b ? (a - b) : (uint32_t)((uint64_t)a + p - b);
}

static inline uint32_t mulmod(uint32_t a, uint32_t b, uint32_t p) {
    return (uint32_t)(((uint64_t)a * b) % p);
}

static inline uint32_t mont_mul(uint32_t a, uint32_t b, uint32_t p, uint32_t pinv) {
    uint64_t t = (uint64_t)a * b;
    uint32_t m = (uint32_t)t * pinv;
    uint64_t mp = (uint64_t)m * p;
    uint64_t s = t + mp;
    uint32_t h = (uint32_t)(s >> 32);
    if (s < t || h >= p) h -= p;
    return h;
}

static uint32_t modinv(uint32_t a, uint32_t p) {
    int64_t t = 0, newt = 1;
    int64_t r = (int64_t)p, newr = (int64_t)a;
    while (newr != 0) {
        int64_t q = r / newr;
        int64_t tmp = t - q * newt; t = newt; newt = tmp;
        tmp = r - q * newr; r = newr; newr = tmp;
    }
    if (t < 0) t += (int64_t)p;
    return (uint32_t)t;
}

static void init_curve_mont(Curve *C) {
    uint32_t p = C->p;
    uint32_t inv = 1;
    for (int i = 0; i < 5; i++) inv *= (2U - p * inv);
    C->pinv = (uint32_t)(0U - inv);
    C->one_mont = (uint32_t)((1ULL << 32) % p);
    C->r2 = (uint32_t)(((__uint128_t)1 << 64) % p);
    C->r3 = (uint32_t)(((__uint128_t)C->r2 << 32) % p);
    C->cap_B = (uint64_t)llround(20.0 * sqrt(M_PI * (double)C->r / 2.0));
}

static Pt ec_add_plain(Pt P, Pt Q, uint32_t a, uint32_t p) {
    if (P.inf) return Q;
    if (Q.inf) return P;
    uint32_t lam;
    if (P.x == Q.x) {
        if (addmod(P.y, Q.y, p) == 0) return (Pt){0, 0, 1};
        uint32_t num = addmod(mulmod(3, mulmod(P.x, P.x, p), p), a, p);
        uint32_t den = addmod(P.y, P.y, p);
        lam = mulmod(num, modinv(den, p), p);
    } else {
        uint32_t num = submod(Q.y, P.y, p);
        uint32_t den = submod(Q.x, P.x, p);
        lam = mulmod(num, modinv(den, p), p);
    }
    uint32_t x3 = submod(submod(mulmod(lam, lam, p), P.x, p), Q.x, p);
    uint32_t y3 = submod(mulmod(lam, submod(P.x, x3, p), p), P.y, p);
    return (Pt){x3, y3, 0};
}

static Pt ec_mul_plain(Pt P, uint32_t k, uint32_t a, uint32_t p) {
    Pt R = {0, 0, 1}, Q = P;
    while (k) {
        if (k & 1U) R = ec_add_plain(R, Q, a, p);
        Q = ec_add_plain(Q, Q, a, p);
        k >>= 1;
    }
    return R;
}

typedef struct {
    uint64_t key; // ((uint64_t)x << 32) | y, 0xFFFFFFFFFFFFFFFFULL = empty
    uint32_t alpha, beta;
} DpEntry;

typedef struct {
    DpEntry *tab;
    uint32_t cap; // power of 2
    uint32_t count;
} DpTable;

static void dp_init(DpTable *T, uint32_t cap) {
    T->cap = cap;
    T->count = 0;
    T->tab = (DpEntry*)malloc((size_t)cap * sizeof(DpEntry));
    for (uint32_t i = 0; i < cap; i++) T->tab[i].key = UINT64_MAX;
}

static void dp_reset(DpTable *T) {
    if (T->cap > 1024) {
        free(T->tab);
        dp_init(T, 256);
    } else {
        T->count = 0;
        for (uint32_t i = 0; i < T->cap; i++) T->tab[i].key = UINT64_MAX;
    }
}

static void dp_free(DpTable *T) {
    free(T->tab);
    T->tab = NULL;
    T->cap = 0;
    T->count = 0;
}

static void dp_grow(DpTable *T) {
    uint32_t ncap = T->cap * 2;
    DpEntry *ntab = (DpEntry*)malloc((size_t)ncap * sizeof(DpEntry));
    for (uint32_t i = 0; i < ncap; i++) ntab[i].key = UINT64_MAX;
    uint32_t mask = ncap - 1;
    for (uint32_t i = 0; i < T->cap; i++) {
        if (T->tab[i].key != UINT64_MAX) {
            uint64_t k = T->tab[i].key;
            uint32_t idx = (uint32_t)(sm64_mix(k)) & mask;
            while (ntab[idx].key != UINT64_MAX) idx = (idx + 1) & mask;
            ntab[idx] = T->tab[i];
        }
    }
    free(T->tab);
    T->tab = ntab;
    T->cap = ncap;
}

// Returns 1 if found (sets out_a, out_b), 0 if inserted newly
static inline int dp_lookup_or_insert(DpTable *T, uint64_t key, uint32_t alpha, uint32_t beta, uint32_t *out_a, uint32_t *out_b) {
    if ((T->count + 1) * 10 >= T->cap * 6) dp_grow(T);
    uint32_t mask = T->cap - 1;
    uint32_t idx = (uint32_t)(sm64_mix(key)) & mask;
    while (T->tab[idx].key != UINT64_MAX) {
        if (T->tab[idx].key == key) {
            *out_a = T->tab[idx].alpha;
            *out_b = T->tab[idx].beta;
            return 1;
        }
        idx = (idx + 1) & mask;
    }
    T->tab[idx].key = key;
    T->tab[idx].alpha = alpha;
    T->tab[idx].beta = beta;
    T->count++;
    return 0;
}

typedef struct {
    int seed;
    uint64_t rng;
    uint32_t secret_n;
    Pt Q_plain;
    // Shared increment table in Montgomery form + plain coords for special fallback
    uint32_t Mx_m[W_TAB], My_m[W_TAB];
    uint32_t Mx_p[W_TAB], My_p[W_TAB];
    uint32_t Ma[W_TAB], Mb[W_TAB];
    // Walkers
    uint32_t wx_m[MAX_J], wy_m[MAX_J];
    uint32_t wx_p[MAX_J]; // plain x kept in sync for branch & DP test
    uint32_t wa[MAX_J], wb[MAX_J];
    uint64_t since_dp[MAX_J];
    int cur_w;
    uint64_t total_steps;
    uint64_t timeouts;
    DpTable dp;
} RunState;

typedef struct {
    uint8_t solved;
    uint32_t secret_n;
    uint32_t cand_n;
    uint64_t steps;
    uint64_t timeouts;
} RunResult;

static void spawn_walker(RunState *R, const Curve *C, int w) {
    Pt P = {C->px, C->py, 0};
    for (;;) {
        uint32_t a = (uint32_t)(sm64_next(&R->rng) % C->r);
        uint32_t b = (uint32_t)(sm64_next(&R->rng) % C->r);
        Pt X = ec_add_plain(ec_mul_plain(P, a, C->a, C->p), ec_mul_plain(R->Q_plain, b, C->a, C->p), C->a, C->p);
        if (!X.inf) {
            R->wa[w] = a;
            R->wb[w] = b;
            R->wx_p[w] = X.x;
            R->wx_m[w] = mont_mul(X.x, C->r2, C->p, C->pinv);
            R->wy_m[w] = mont_mul(X.y, C->r2, C->p, C->pinv);
            R->since_dp[w] = 0;
            return;
        }
    }
}

static void init_run(RunState *R, const Curve *C, int J, int T, int ui, int seed) {
    R->seed = seed;
    R->rng = make_seed(C->k, C->cid, J, T, ui, seed);
    R->secret_n = 1U + (uint32_t)(sm64_next(&R->rng) % (C->r - 1U));
    Pt P = {C->px, C->py, 0};
    R->Q_plain = ec_mul_plain(P, R->secret_n, C->a, C->p);
    for (int m = 0; m < W_TAB; m++) {
        for (;;) {
            uint32_t a = (uint32_t)(sm64_next(&R->rng) % C->r);
            uint32_t b = (uint32_t)(sm64_next(&R->rng) % C->r);
            Pt M = ec_add_plain(ec_mul_plain(P, a, C->a, C->p), ec_mul_plain(R->Q_plain, b, C->a, C->p), C->a, C->p);
            if (!M.inf) {
                R->Ma[m] = a;
                R->Mb[m] = b;
                R->Mx_p[m] = M.x;
                R->My_p[m] = M.y;
                R->Mx_m[m] = mont_mul(M.x, C->r2, C->p, C->pinv);
                R->My_m[m] = mont_mul(M.y, C->r2, C->p, C->pinv);
                break;
            }
        }
    }
    for (int w = 0; w < J; w++) spawn_walker(R, C, w);
    R->cur_w = 0;
    R->total_steps = 0;
    R->timeouts = 0;
    dp_reset(&R->dp);
}

static inline uint32_t branch_of(uint32_t x_plain) {
    return (uint32_t)((x_plain * 0x9E3779B1U) >> 26) & 63U;
}

static void run_cell_batch(const Curve *C, int J, int T, int ui, int off, int n_seeds, int seed0, RunResult *out_res) {
    int dpbits = C->k / 2 + off;
    uint32_t dpmask = (1U << dpbits) - 1U;
    uint64_t timeout_limit = ((uint64_t)T) << dpbits;
    uint64_t cap_B = C->cap_B;
    uint32_t p = C->p, pinv = C->pinv, r = C->r;
    Pt P_plain = {C->px, C->py, 0};

    int n_slots = n_seeds < BATCH_MAX ? n_seeds : BATCH_MAX;
    RunState *slots = (RunState*)malloc((size_t)n_slots * sizeof(RunState));
    for (int i = 0; i < n_slots; i++) dp_init(&slots[i].dp, 256);

    int active[BATCH_MAX];
    int n_act = 0;
    int next_seed_idx = 0;
    while (n_act < n_slots && next_seed_idx < n_seeds) {
        init_run(&slots[n_act], C, J, T, ui, seed0 + next_seed_idx);
        active[n_act] = n_act;
        n_act++;
        next_seed_idx++;
    }

    uint32_t dx[BATCH_MAX], pref[BATCH_MAX], inv_m[BATCH_MAX];
    uint32_t br[BATCH_MAX];
    uint8_t special[BATCH_MAX];

    while (n_act > 0) {
        // 1. Gather dx in Montgomery form
        for (int i = 0; i < n_act; i++) {
            RunState *R = &slots[active[i]];
            int w = R->cur_w;
            uint32_t m = branch_of(R->wx_p[w]);
            br[i] = m;
            uint32_t d = submod(R->Mx_m[m], R->wx_m[w], p);
            if (d == 0) {
                special[i] = 1;
                dx[i] = C->one_mont;
            } else {
                special[i] = 0;
                dx[i] = d;
            }
        }

        // 2. Simultaneous Montgomery batch inversion
        pref[0] = dx[0];
        for (int i = 1; i < n_act; i++) {
            pref[i] = mont_mul(pref[i - 1], dx[i], p, pinv);
        }
        uint32_t inv_run = mont_mul(modinv(pref[n_act - 1], p), C->r3, p, pinv);
        for (int i = n_act - 1; i >= 1; i--) {
            inv_m[i] = mont_mul(inv_run, pref[i - 1], p, pinv);
            inv_run = mont_mul(inv_run, dx[i], p, pinv);
        }
        inv_m[0] = inv_run;

        // 3. Complete EC step, DP check, timeout, refill finished slots
        int i = 0;
        while (i < n_act) {
            int sidx = active[i];
            RunState *R = &slots[sidx];
            int w = R->cur_w;
            uint32_t m = br[i];

            int hit_inf = 0;
            uint32_t x3_p = 0, x3_m = 0, y3_m = 0;
            if (!special[i]) {
                uint32_t dy = submod(R->My_m[m], R->wy_m[w], p);
                uint32_t lam = mont_mul(dy, inv_m[i], p, pinv);
                uint32_t lam2 = mont_mul(lam, lam, p, pinv);
                x3_m = submod(submod(lam2, R->wx_m[w], p), R->Mx_m[m], p);
                y3_m = submod(mont_mul(lam, submod(R->wx_m[w], x3_m, p), p, pinv), R->wy_m[w], p);
                x3_p = mont_mul(x3_m, 1U, p, pinv);
            } else {
                uint32_t wy_p = mont_mul(R->wy_m[w], 1U, p, pinv);
                Pt Wp = {R->wx_p[w], wy_p, 0};
                Pt Mp = {R->Mx_p[m], R->My_p[m], 0};
                Pt Z = ec_add_plain(Wp, Mp, C->a, p);
                if (Z.inf) {
                    hit_inf = 1;
                } else {
                    x3_p = Z.x;
                    x3_m = mont_mul(Z.x, C->r2, p, pinv);
                    y3_m = mont_mul(Z.y, C->r2, p, pinv);
                }
            }

            R->total_steps++;
            R->since_dp[w]++;
            R->wa[w] = addmod(R->wa[w], R->Ma[m], r);
            R->wb[w] = addmod(R->wb[w], R->Mb[m], r);

            int done = 0;
            int solved = 0;
            uint32_t cand = 0;

            if (hit_inf) {
                spawn_walker(R, C, w);
            } else {
                R->wx_m[w] = x3_m;
                R->wy_m[w] = y3_m;
                R->wx_p[w] = x3_p;

                if ((x3_p & dpmask) == 0U) {
                    R->since_dp[w] = 0;
                    uint32_t y3_p = mont_mul(y3_m, 1U, p, pinv);
                    uint64_t key = ((uint64_t)x3_p << 32) | (uint64_t)y3_p;
                    uint32_t a0 = 0, b0 = 0;
                    if (dp_lookup_or_insert(&R->dp, key, R->wa[w], R->wb[w], &a0, &b0)) {
                        uint32_t db = submod(R->wb[w], b0, r);
                        if (db != 0U) {
                            uint32_t da = submod(a0, R->wa[w], r);
                            cand = mulmod(da, modinv(db, r), r);
                            Pt chk = ec_mul_plain(P_plain, cand, C->a, p);
                            if (chk.inf || chk.x != R->Q_plain.x || chk.y != R->Q_plain.y || cand != R->secret_n) {
                                fprintf(stderr, "FATAL VERIFY MISMATCH k=%d cid=%d J=%d T=%d ui=%d seed=%d cand=%u secret=%u\n",
                                        C->k, C->cid, J, T, ui, R->seed, cand, R->secret_n);
                                exit(9);
                            }
                            solved = 1;
                            done = 1;
                        } else {
                            spawn_walker(R, C, w);
                        }
                    }
                } else if (R->since_dp[w] >= timeout_limit) {
                    R->timeouts++;
                    spawn_walker(R, C, w);
                }
            }

            if (!done && R->total_steps >= cap_B) {
                done = 1;
            }

            R->cur_w = (w + 1 == J) ? 0 : (w + 1);

            if (done) {
                int ridx = R->seed - seed0;
                out_res[ridx].solved = (uint8_t)solved;
                out_res[ridx].secret_n = R->secret_n;
                out_res[ridx].cand_n = cand;
                out_res[ridx].steps = R->total_steps;
                out_res[ridx].timeouts = R->timeouts;

                if (next_seed_idx < n_seeds) {
                    init_run(R, C, J, T, ui, seed0 + next_seed_idx);
                    next_seed_idx++;
                    i++;
                } else {
                    // swap-remove from active; also swap br/inv_m? No, we only access i..n_act-1 sequentially!
                    // Wait: active[n_act - 1] hasn't been processed yet if we swap it into i, and its br/inv_m is at n_act-1!
                    // So swap ALL per-iteration arrays at (i, n_act - 1) before shrinking n_act!
                    n_act--;
                    if (i < n_act) {
                        active[i] = active[n_act];
                        br[i] = br[n_act];
                        inv_m[i] = inv_m[n_act];
                        special[i] = special[n_act];
                    }
                    // do not increment i: process the swapped-in element next
                }
            } else {
                i++;
            }
        }
    }

    for (int i = 0; i < n_slots; i++) dp_free(&slots[i].dp);
    free(slots);
}

// Job structure for parallel grid execution
typedef struct {
    int ki, cid, ji, ti, ui;
} Job;

static Curve g_curves[3][25];
static const int g_ks[3] = {24, 28, 32};
static const int g_Js[3] = {1, 4, 16};
static const int g_Ts[4] = {1, 4, 8, 16};
static const int g_offs[6] = {-4, -2, -1, 0, 1, 2};
static int g_n_curves = 25;
static int g_n_seeds = 80;
static int g_seed0 = 0;

// Output arrays indexed by [cell = ((ki*3 + ji)*4 + ti)][cid][ui][seed]
// cell in 0..35, cid in 0..24, ui in 0..5, seed in 0..79
static uint8_t *g_solved = NULL;
static uint64_t *g_cell_steps = NULL;    // [36 * 25 * 6]
static uint64_t *g_cell_timeouts = NULL; // [36 * 25 * 6]

// Sample witness rows: 10 per cell (first solved run per cid=0..9 at ui=3 i.e. u=1, or ui=2 u=1/2)
typedef struct {
    int k, cid, J, T, ui, seed;
    uint8_t solved;
    uint32_t secret_n, cand_n;
    uint64_t steps, timeouts;
} Witness;
static Witness g_witnesses[36 * 10];

static Job *g_jobs = NULL;
static int g_n_jobs = 0;
static int g_next_job = 0;
static pthread_mutex_t g_mtx = PTHREAD_MUTEX_INITIALIZER;

static void *worker_fn(void *arg) {
    (void)arg;
    RunResult *res = (RunResult*)malloc((size_t)g_n_seeds * sizeof(RunResult));
    for (;;) {
        int jid;
        pthread_mutex_lock(&g_mtx);
        jid = g_next_job++;
        pthread_mutex_unlock(&g_mtx);
        if (jid >= g_n_jobs) break;

        Job jb = g_jobs[jid];
        const Curve *C = &g_curves[jb.ki][jb.cid];
        int J = g_Js[jb.ji];
        int T = g_Ts[jb.ti];
        int off = g_offs[jb.ui];
        run_cell_batch(C, J, T, jb.ui, off, g_n_seeds, g_seed0, res);

        int cell = (jb.ki * 3 + jb.ji) * 4 + jb.ti;
        size_t base_ccu = ((size_t)cell * (size_t)g_n_curves + (size_t)jb.cid) * 6ULL + (size_t)jb.ui;
        size_t base_bit = base_ccu * (size_t)g_n_seeds;
        uint64_t sum_steps = 0, sum_to = 0;
        for (int s = 0; s < g_n_seeds; s++) {
            g_solved[base_bit + (size_t)s] = res[s].solved;
            sum_steps += res[s].steps;
            sum_to += res[s].timeouts;
        }
        g_cell_steps[base_ccu] = sum_steps;
        g_cell_timeouts[base_ccu] = sum_to;

        // Save 10 witness rows per cell: cid 0..9 at ui=3 (u=1), seed=0 (or first solved seed)
        if (jb.ui == 3 && jb.cid < 10) {
            int pick = 0;
            for (int s = 0; s < g_n_seeds; s++) {
                if (res[s].solved) { pick = s; break; }
            }
            Witness *W = &g_witnesses[cell * 10 + jb.cid];
            W->k = C->k; W->cid = jb.cid; W->J = J; W->T = T; W->ui = jb.ui;
            W->seed = g_seed0 + pick;
            W->solved = res[pick].solved;
            W->secret_n = res[pick].secret_n;
            W->cand_n = res[pick].cand_n;
            W->steps = res[pick].steps;
            W->timeouts = res[pick].timeouts;
        }
    }
    free(res);
    return NULL;
}

static void load_curves(const char *path) {
    FILE *fp = fopen(path, "r");
    if (!fp) { perror("curves"); exit(1); }
    char line[256];
    while (fgets(line, sizeof(line), fp)) {
        if (line[0] == '#' || line[0] == '\n') continue;
        int k, cid;
        unsigned long long p, a, b, r, px, py;
        if (sscanf(line, "%d %d %llu %llu %llu %llu %llu %llu", &k, &cid, &p, &a, &b, &r, &px, &py) == 8) {
            int ki = (k == 24) ? 0 : (k == 28 ? 1 : 2);
            Curve *C = &g_curves[ki][cid];
            C->k = k; C->cid = cid;
            C->p = (uint32_t)p; C->a = (uint32_t)a; C->b = (uint32_t)b;
            C->r = (uint32_t)r; C->px = (uint32_t)px; C->py = (uint32_t)py;
            init_curve_mont(C);
        }
    }
    fclose(fp);
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage:\n  %s audit <curves.txt>\n  %s run <curves.txt> <out_prefix> <n_threads> [n_seeds]\n", argv[0], argv[0]);
        return 1;
    }
    if (strcmp(argv[1], "audit") == 0) {
        load_curves(argv[2]);
        // Run 18 deterministic k=24 rows spanning J in {1,4,16}, T in {1,4,8,16}, u in {1/16..4}
        int cases[18][5] = {
            {0, 0, 1,  1, 0}, {0, 0, 1,  1, 2}, {0, 0, 1,  1, 3}, {0, 0, 1,  1, 5},
            {0, 1, 1,  4, 3}, {0, 2, 1,  8, 4}, {0, 3, 1, 16, 3},
            {0, 4, 4,  1, 1}, {0, 5, 4,  1, 3}, {0, 6, 4,  4, 3}, {0, 7, 4,  8, 4}, {0, 8, 4, 16, 5},
            {0, 9, 16, 1, 2}, {0, 10,16, 1, 3}, {0, 11,16, 4, 3}, {0, 12,16, 8, 4}, {0, 13,16,16, 3}, {0, 14,16,16, 5}
        };
        for (int c = 0; c < 18; c++) {
            int ki = cases[c][0], cid = cases[c][1], J = cases[c][2], T = cases[c][3], ui = cases[c][4];
            RunResult rr[4];
            run_cell_batch(&g_curves[ki][cid], J, T, ui, g_offs[ui], 4, 0, rr);
            for (int s = 0; s < 4; s++) {
                if (s == 0) {
                    printf("AUDIT k=%d cid=%d J=%d T=%d ui=%d seed=%d solved=%u secret=%u cand=%u steps=%llu timeouts=%llu\n",
                           g_curves[ki][cid].k, cid, J, T, ui, s,
                           rr[s].solved, rr[s].secret_n, rr[s].cand_n,
                           (unsigned long long)rr[s].steps, (unsigned long long)rr[s].timeouts);
                }
            }
        }
        return 0;
    }

    if (strcmp(argv[1], "run") == 0) {
        load_curves(argv[2]);
        const char *prefix = argv[3];
        int n_threads = atoi(argv[4]);
        if (argc >= 6) g_n_seeds = atoi(argv[5]);

        size_t total_ccu = 36ULL * (size_t)g_n_curves * 6ULL;
        size_t total_runs = total_ccu * (size_t)g_n_seeds;
        g_solved = (uint8_t*)calloc(total_runs, 1);
        g_cell_steps = (uint64_t*)calloc(total_ccu, sizeof(uint64_t));
        g_cell_timeouts = (uint64_t*)calloc(total_ccu, sizeof(uint64_t));

        g_n_jobs = 3 * g_n_curves * 3 * 4 * 6;
        g_jobs = (Job*)malloc((size_t)g_n_jobs * sizeof(Job));
        int idx = 0;
        // Schedule k=32 first (heaviest jobs first for optimal load balancing!)
        for (int ki = 2; ki >= 0; ki--) {
            for (int ji = 0; ji < 3; ji++) {
                for (int ti = 0; ti < 4; ti++) {
                    for (int ui = 5; ui >= 0; ui--) {
                        for (int cid = 0; cid < g_n_curves; cid++) {
                            g_jobs[idx++] = (Job){ki, cid, ji, ti, ui};
                        }
                    }
                }
            }
        }

        struct timespec t0, t1;
        clock_gettime(CLOCK_MONOTONIC, &t0);

        pthread_t *th = (pthread_t*)malloc((size_t)n_threads * sizeof(pthread_t));
        for (int t = 0; t < n_threads; t++) pthread_create(&th[t], NULL, worker_fn, NULL);
        for (int t = 0; t < n_threads; t++) pthread_join(th[t], NULL);
        free(th);

        clock_gettime(CLOCK_MONOTONIC, &t1);
        double dt = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);

        uint64_t total_solved = 0, total_steps = 0, total_to = 0;
        for (size_t i = 0; i < total_runs; i++) total_solved += g_solved[i];
        for (size_t i = 0; i < total_ccu; i++) {
            total_steps += g_cell_steps[i];
            total_to += g_cell_timeouts[i];
        }
        printf("DONE runs=%zu solved=%llu steps=%llu timeouts=%llu elapsed=%.2fs rate=%.2fM_steps/s\n",
               total_runs, (unsigned long long)total_solved, (unsigned long long)total_steps,
               (unsigned long long)total_to, dt, (double)total_steps / (dt * 1e6));

        // Write raw solved bytes
        char path[512];
        snprintf(path, sizeof(path), "%s.solved.bin", prefix);
        FILE *f = fopen(path, "wb");
        fwrite(g_solved, 1, total_runs, f);
        fclose(f);

        // Write per-(cell,cid,ui) summary TSV
        snprintf(path, sizeof(path), "%s.ccu.tsv", prefix);
        f = fopen(path, "w");
        fprintf(f, "cell\tk\tJ\tT\tcid\tui\tn_seeds\tsolved\tsteps\ttimeouts\n");
        for (int ki = 0; ki < 3; ki++)
          for (int ji = 0; ji < 3; ji++)
            for (int ti = 0; ti < 4; ti++) {
              int cell = (ki * 3 + ji) * 4 + ti;
              for (int cid = 0; cid < g_n_curves; cid++)
                for (int ui = 0; ui < 6; ui++) {
                  size_t ccu = ((size_t)cell * (size_t)g_n_curves + (size_t)cid) * 6ULL + (size_t)ui;
                  size_t b = ccu * (size_t)g_n_seeds;
                  int sv = 0;
                  for (int s = 0; s < g_n_seeds; s++) sv += g_solved[b + (size_t)s];
                  fprintf(f, "%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%llu\t%llu\n",
                          cell, g_ks[ki], g_Js[ji], g_Ts[ti], cid, ui, g_n_seeds, sv,
                          (unsigned long long)g_cell_steps[ccu], (unsigned long long)g_cell_timeouts[ccu]);
                }
            }
        fclose(f);

        // Write witness rows TSV
        snprintf(path, sizeof(path), "%s.witnesses.tsv", prefix);
        f = fopen(path, "w");
        fprintf(f, "k\tcid\tJ\tT\tui\tseed\tsolved\tsecret_n\tcand_n\tsteps\ttimeouts\n");
        for (int i = 0; i < 36 * 10; i++) {
            Witness *W = &g_witnesses[i];
            fprintf(f, "%d\t%d\t%d\t%d\t%d\t%d\t%u\t%u\t%u\t%llu\t%llu\n",
                    W->k, W->cid, W->J, W->T, W->ui, W->seed,
                    W->solved, W->secret_n, W->cand_n,
                    (unsigned long long)W->steps, (unsigned long long)W->timeouts);
        }
        fclose(f);

        free(g_jobs);
        free(g_solved);
        free(g_cell_steps);
        free(g_cell_timeouts);
        return 0;
    }
    return 1;
}
