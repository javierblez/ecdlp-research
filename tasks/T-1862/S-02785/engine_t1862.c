#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
#include <time.h>

#define W_WALKERS 16
#define MAX_J 64
#define R_POOL 256
#define S_BATCH 8
#define B_WALKERS (S_BATCH * W_WALKERS)
#define DP_MASK 255ULL
#define MAX_CAP_STEPS 10000000ULL

typedef struct {
    int cid;
    uint64_t c, p, b, r, px, py;
} Curve;

typedef struct {
    uint64_t x, y;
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

static uint64_t make_session_seed(int J, int cid, int sid) {
    uint64_t h = 0x543138363247454DULL; // "T1862GEM"
    h = sm64_mix(h ^ (uint64_t)J);
    h = sm64_mix(h ^ ((uint64_t)cid * 0x9e3779b97f4a7c15ULL));
    h = sm64_mix(h ^ ((uint64_t)sid * 0xbf58476d1ce4e5b9ULL));
    return h;
}

static inline uint64_t addmod(uint64_t a, uint64_t b, uint64_t m) {
    uint64_t s = a + b;
    return s >= m ? s - m : s;
}

static inline uint64_t submod(uint64_t a, uint64_t b, uint64_t m) {
    return a >= b ? (a - b) : (a + m - b);
}

// Exact pseudo-Mersenne mulmod for p = 2^40 - c with c < 2^15
static inline uint64_t mulmod_pm(uint64_t a, uint64_t b, uint64_t p, uint64_t c) {
    __uint128_t t = (__uint128_t)a * b;
    uint64_t lo = (uint64_t)t & ((1ULL << 40) - 1ULL);
    uint64_t hi = (uint64_t)(t >> 40);
    uint64_t s = lo + hi * c;
    uint64_t u = (s & ((1ULL << 40) - 1ULL)) + (s >> 40) * c;
    return u >= p ? u - p : u;
}

static inline uint64_t mulmod_gen(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)(((__uint128_t)a * b) % m);
}

static uint64_t modinv(uint64_t a, uint64_t m) {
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

// j=0 curve (a = 0) plain addition & scalar mul
static Pt ec_add(Pt P, Pt Q, uint64_t p, uint64_t c) {
    if (P.inf) return Q;
    if (Q.inf) return P;
    uint64_t lam;
    if (P.x == Q.x) {
        if (addmod(P.y, Q.y, p) == 0) return (Pt){0, 0, 1};
        uint64_t xx = mulmod_pm(P.x, P.x, p, c);
        uint64_t num = addmod(addmod(xx, xx, p), xx, p);
        uint64_t den = addmod(P.y, P.y, p);
        lam = mulmod_pm(num, modinv(den, p), p, c);
    } else {
        uint64_t num = submod(Q.y, P.y, p);
        uint64_t den = submod(Q.x, P.x, p);
        lam = mulmod_pm(num, modinv(den, p), p, c);
    }
    uint64_t x3 = submod(submod(mulmod_pm(lam, lam, p, c), P.x, p), Q.x, p);
    uint64_t y3 = submod(mulmod_pm(lam, submod(P.x, x3, p), p, c), P.y, p);
    return (Pt){x3, y3, 0};
}

static Pt ec_mul(Pt P, uint64_t k, uint64_t p, uint64_t c) {
    Pt R = {0, 0, 1}, Q = P;
    while (k) {
        if (k & 1ULL) R = ec_add(R, Q, p, c);
        Q = ec_add(Q, Q, p, c);
        k >>= 1;
    }
    return R;
}

typedef struct {
    uint64_t key; // canonical x; UINT64_MAX = empty
    uint64_t alpha, beta;
} DpEntry;

typedef struct {
    DpEntry *tab;
    uint32_t cap;
    uint32_t count;
} DpTable;

static void dp_init(DpTable *T, uint32_t cap) {
    T->cap = cap;
    T->count = 0;
    T->tab = (DpEntry*)malloc((size_t)cap * sizeof(DpEntry));
    for (uint32_t i = 0; i < cap; i++) T->tab[i].key = UINT64_MAX;
}

static void dp_reset(DpTable *T) {
    if (T->cap > 32768) {
        free(T->tab);
        dp_init(T, 16384);
    } else {
        T->count = 0;
        for (uint32_t i = 0; i < T->cap; i++) T->tab[i].key = UINT64_MAX;
    }
}

static void dp_free(DpTable *T) {
    free(T->tab);
    T->tab = NULL;
}

static void dp_grow(DpTable *T) {
    uint32_t ncap = T->cap * 2;
    DpEntry *ntab = (DpEntry*)malloc((size_t)ncap * sizeof(DpEntry));
    for (uint32_t i = 0; i < ncap; i++) ntab[i].key = UINT64_MAX;
    uint32_t mask = ncap - 1;
    for (uint32_t i = 0; i < T->cap; i++) {
        if (T->tab[i].key != UINT64_MAX) {
            uint32_t idx = (uint32_t)sm64_mix(T->tab[i].key) & mask;
            while (ntab[idx].key != UINT64_MAX) idx = (idx + 1) & mask;
            ntab[idx] = T->tab[i];
        }
    }
    free(T->tab);
    T->tab = ntab;
    T->cap = ncap;
}

static inline int dp_lookup_or_insert(DpTable *T, uint64_t key, uint64_t a, uint64_t b, uint64_t *oa, uint64_t *ob) {
    if ((T->count + 1) * 10 >= T->cap * 6) dp_grow(T);
    uint32_t mask = T->cap - 1;
    uint32_t idx = (uint32_t)sm64_mix(key) & mask;
    while (T->tab[idx].key != UINT64_MAX) {
        if (T->tab[idx].key == key) {
            *oa = T->tab[idx].alpha;
            *ob = T->tab[idx].beta;
            return 1;
        }
        idx = (idx + 1) & mask;
    }
    T->tab[idx].key = key;
    T->tab[idx].alpha = a;
    T->tab[idx].beta = b;
    T->count++;
    return 0;
}

typedef struct {
    int sid;
    int active;
    uint64_t rng;
    uint64_t secret_n;
    Pt Q;
    // Jump table G[0..J-1] (canonical even y)
    uint64_t Gx[MAX_J], Gy[MAX_J], Ga[MAX_J], Gb[MAX_J];
    // Restart jump pool R[0..R_POOL-1]
    uint64_t Rx[R_POOL], Ry[R_POOL], Ra[R_POOL], Rb[R_POOL];
    // Walkers
    uint64_t wx[W_WALKERS], wy[W_WALKERS], wa[W_WALKERS], wb[W_WALKERS];
    uint64_t hist_x[W_WALKERS][16];
    uint32_t depth[W_WALKERS];
    // Counters
    uint64_t normal_steps;
    uint64_t restarts;
    uint64_t depth_cnt[13];
    uint64_t events[13];
    uint64_t cand_n;
    int solved;
    DpTable dp;
} Session;

static inline void canon_state(uint64_t *y, uint64_t *a, uint64_t *b, uint64_t p, uint64_t r) {
    if (*y & 1ULL) {
        *y = p - *y;
        *a = (*a == 0) ? 0 : (r - *a);
        *b = (*b == 0) ? 0 : (r - *b);
    }
}

static inline uint32_t jump_index(uint64_t x, uint32_t jmask) {
    return (uint32_t)((x >> 8) & (uint64_t)jmask);
}

static void init_session(Session *S, const Curve *C, int J, int sid) {
    S->sid = sid;
    S->active = 1;
    S->solved = 0;
    S->cand_n = 0;
    S->normal_steps = 0;
    S->restarts = 0;
    memset(S->depth_cnt, 0, sizeof(S->depth_cnt));
    memset(S->events, 0, sizeof(S->events));
    dp_reset(&S->dp);

    S->rng = make_session_seed(J, C->cid, sid);
    S->secret_n = 1ULL + (sm64_next(&S->rng) % (C->r - 1ULL));
    Pt P = {C->px, C->py, 0};
    S->Q = ec_mul(P, S->secret_n, C->p, C->c);

    for (int j = 0; j < J; j++) {
        for (;;) {
            uint64_t a = sm64_next(&S->rng) % C->r;
            uint64_t b = sm64_next(&S->rng) % C->r;
            Pt G = ec_add(ec_mul(P, a, C->p, C->c), ec_mul(S->Q, b, C->p, C->c), C->p, C->c);
            if (!G.inf) {
                canon_state(&G.y, &a, &b, C->p, C->r);
                S->Gx[j] = G.x; S->Gy[j] = G.y; S->Ga[j] = a; S->Gb[j] = b;
                break;
            }
        }
    }
    for (int q = 0; q < R_POOL; q++) {
        for (;;) {
            uint64_t a = sm64_next(&S->rng) % C->r;
            uint64_t b = sm64_next(&S->rng) % C->r;
            Pt R = ec_add(ec_mul(P, a, C->p, C->c), ec_mul(S->Q, b, C->p, C->c), C->p, C->c);
            if (!R.inf) {
                canon_state(&R.y, &a, &b, C->p, C->r);
                S->Rx[q] = R.x; S->Ry[q] = R.y; S->Ra[q] = a; S->Rb[q] = b;
                break;
            }
        }
    }
    for (int w = 0; w < W_WALKERS; w++) {
        for (;;) {
            uint64_t a = sm64_next(&S->rng) % C->r;
            uint64_t b = sm64_next(&S->rng) % C->r;
            Pt X = ec_add(ec_mul(P, a, C->p, C->c), ec_mul(S->Q, b, C->p, C->c), C->p, C->c);
            if (!X.inf) {
                canon_state(&X.y, &a, &b, C->p, C->r);
                S->wx[w] = X.x; S->wy[w] = X.y; S->wa[w] = a; S->wb[w] = b;
                S->depth[w] = 0;
                S->hist_x[w][0] = X.x;
                break;
            }
        }
    }
}

typedef struct {
    int cid;
    uint64_t attempted;
    uint64_t verified;
    uint64_t censored;
    uint64_t normal_additions;
    uint64_t restarts;
    uint64_t events[13];
    uint64_t eligible[13];
} CurveAgg;

typedef struct {
    int cid, sid;
    uint8_t solved;
    uint64_t secret_n, cand_n, normal_steps, restarts;
    uint64_t events[13];
    uint64_t eligible[13];
} Witness;

// Run a range of sessions [sid_lo, sid_hi) on curve C in 4-session (64-walker) batched mode
static void run_curve_chunk(const Curve *C, int J, int sid_lo, int sid_hi, CurveAgg *agg, Witness *wit_out, int wit_max) {
    uint64_t p = C->p, c = C->c, r = C->r;
    uint32_t jmask = (uint32_t)(J - 1);
    Pt P_pt = {C->px, C->py, 0};

    Session slots[S_BATCH];
    for (int s = 0; s < S_BATCH; s++) {
        dp_init(&slots[s].dp, 16384);
        slots[s].active = 0;
    }

    int next_sid = sid_lo;
    int n_active_sess = 0;
    for (int s = 0; s < S_BATCH && next_sid < sid_hi; s++) {
        init_session(&slots[s], C, J, next_sid++);
        n_active_sess++;
    }

    uint64_t dx[B_WALKERS], pref[B_WALKERS], inv[B_WALKERS];
    uint32_t jidx[B_WALKERS];
    uint8_t spec[B_WALKERS];
    int map_s[B_WALKERS], map_w[B_WALKERS];

    // Restart mini-batch arrays
    int rst_s[B_WALKERS], rst_w[B_WALKERS], rst_q[B_WALKERS];
    uint64_t rdx[B_WALKERS], rpref[B_WALKERS], rinv[B_WALKERS];
    uint8_t rspec[B_WALKERS];

    while (n_active_sess > 0) {
        int nb = 0;
        for (int s = 0; s < S_BATCH; s++) {
            if (!slots[s].active) continue;
            Session *S = &slots[s];
            for (int w = 0; w < W_WALKERS; w++) {
                uint32_t j = jump_index(S->wx[w], jmask);
                uint64_t d = submod(S->Gx[j], S->wx[w], p);
                map_s[nb] = s;
                map_w[nb] = w;
                jidx[nb] = j;
                if (d == 0ULL) {
                    spec[nb] = 1;
                    dx[nb] = 1ULL;
                } else {
                    spec[nb] = 0;
                    dx[nb] = d;
                }
                nb++;
            }
        }

        // Batch inversion for all active walkers (up to 64-way!)
        pref[0] = dx[0];
        for (int i = 1; i < nb; i++) pref[i] = mulmod_pm(pref[i - 1], dx[i], p, c);
        uint64_t inv_run = modinv(pref[nb - 1], p);
        for (int i = nb - 1; i >= 1; i--) {
            inv[i] = mulmod_pm(inv_run, pref[i - 1], p, c);
            inv_run = mulmod_pm(inv_run, dx[i], p, c);
        }
        inv[0] = inv_run;

        int nrst = 0;
        for (int i = 0; i < nb; i++) {
            int s = map_s[i], w = map_w[i];
            Session *S = &slots[s];
            if (!S->active) continue; // another walker in same session already solved this round

            uint32_t j = jidx[i];
            uint64_t x3 = 0, y3 = 0;
            int hit_inf = 0;
            if (!spec[i]) {
                uint64_t dy = submod(S->Gy[j], S->wy[w], p);
                uint64_t lam = mulmod_pm(dy, inv[i], p, c);
                x3 = submod(submod(mulmod_pm(lam, lam, p, c), S->wx[w], p), S->Gx[j], p);
                y3 = submod(mulmod_pm(lam, submod(S->wx[w], x3, p), p, c), S->wy[w], p);
            } else {
                Pt Z = ec_add((Pt){S->wx[w], S->wy[w], 0}, (Pt){S->Gx[j], S->Gy[j], 0}, p, c);
                if (Z.inf) hit_inf = 1;
                else { x3 = Z.x; y3 = Z.y; }
            }

            uint64_t a3 = addmod(S->wa[w], S->Ga[j], r);
            uint64_t b3 = addmod(S->wb[w], S->Gb[j], r);
            S->normal_steps++;

            if (hit_inf) {
                // Rare infinity: respawn directly via ec_add
                int q = (int)(sm64_next(&S->rng) & (R_POOL - 1));
                S->wx[w] = S->Rx[q]; S->wy[w] = S->Ry[q];
                S->wa[w] = S->Ra[q]; S->wb[w] = S->Rb[q];
                S->depth[w] = 0;
                S->hist_x[w][0] = S->wx[w];
                S->restarts++;
                continue;
            }

            canon_state(&y3, &a3, &b3, p, r);
            S->wx[w] = x3; S->wy[w] = y3; S->wa[w] = a3; S->wb[w] = b3;

            uint32_t d = S->depth[w] + 1U;
            S->depth[w] = d;
            uint32_t maxL = d < 12U ? d : 12U;
            S->depth_cnt[maxL]++;

            // Check repeat at lag 1..maxL
            uint64_t *hx = S->hist_x[w];
            int hit_lag = 0;
            for (uint32_t L = 1; L <= maxL; L++) {
                if (x3 == hx[(d - L) & 15U]) {
                    hit_lag = (int)L;
                    break;
                }
            }

            if (hit_lag) {
                S->events[hit_lag]++;
                S->restarts++;
                int q = (int)(sm64_next(&S->rng) & (R_POOL - 1));
                rst_s[nrst] = s;
                rst_w[nrst] = w;
                rst_q[nrst] = q;
                uint64_t rd = submod(S->Rx[q], x3, p);
                if (rd == 0ULL) { rspec[nrst] = 1; rdx[nrst] = 1ULL; }
                else { rspec[nrst] = 0; rdx[nrst] = rd; }
                nrst++;
            } else {
                hx[d & 15U] = x3;
                if ((x3 & DP_MASK) == 0ULL) {
                    uint64_t a0 = 0, b0 = 0;
                    if (dp_lookup_or_insert(&S->dp, x3, a3, b3, &a0, &b0)) {
                        uint64_t db = submod(b3, b0, r);
                        if (db != 0ULL) {
                            uint64_t da = submod(a0, a3, r);
                            uint64_t cand = mulmod_gen(da, modinv(db, r), r);
                            Pt chk = ec_mul(P_pt, cand, p, c);
                            if (chk.inf || chk.x != S->Q.x || chk.y != S->Q.y || cand != S->secret_n) {
                                fprintf(stderr, "FATAL VERIFY MISMATCH cid=%d sid=%d cand=%llu secret=%llu\n",
                                        C->cid, S->sid, (unsigned long long)cand, (unsigned long long)S->secret_n);
                                exit(9);
                            }
                            S->solved = 1;
                            S->cand_n = cand;
                            S->active = 0;
                        }
                    }
                }
            }

            if (S->active && S->normal_steps >= MAX_CAP_STEPS) {
                S->active = 0;
            }
        }

        // Batch-execute all restarts from this round (only for still-active sessions)
        int nrst_act = 0;
        for (int i = 0; i < nrst; i++) {
            if (slots[rst_s[i]].active) {
                if (nrst_act != i) {
                    rst_s[nrst_act] = rst_s[i];
                    rst_w[nrst_act] = rst_w[i];
                    rst_q[nrst_act] = rst_q[i];
                    rdx[nrst_act] = rdx[i];
                    rspec[nrst_act] = rspec[i];
                }
                nrst_act++;
            }
        }
        if (nrst_act > 0) {
            rpref[0] = rdx[0];
            for (int i = 1; i < nrst_act; i++) rpref[i] = mulmod_pm(rpref[i - 1], rdx[i], p, c);
            uint64_t rinv_run = modinv(rpref[nrst_act - 1], p);
            for (int i = nrst_act - 1; i >= 1; i--) {
                rinv[i] = mulmod_pm(rinv_run, rpref[i - 1], p, c);
                rinv_run = mulmod_pm(rinv_run, rdx[i], p, c);
            }
            rinv[0] = rinv_run;
            for (int i = 0; i < nrst_act; i++) {
                Session *S = &slots[rst_s[i]];
                int w = rst_w[i], q = rst_q[i];
                uint64_t x3 = 0, y3 = 0;
                uint64_t a3 = addmod(S->wa[w], S->Ra[q], r);
                uint64_t b3 = addmod(S->wb[w], S->Rb[q], r);
                if (!rspec[i]) {
                    uint64_t dy = submod(S->Ry[q], S->wy[w], p);
                    uint64_t lam = mulmod_pm(dy, rinv[i], p, c);
                    x3 = submod(submod(mulmod_pm(lam, lam, p, c), S->wx[w], p), S->Rx[q], p);
                    y3 = submod(mulmod_pm(lam, submod(S->wx[w], x3, p), p, c), S->wy[w], p);
                    canon_state(&y3, &a3, &b3, p, r);
                } else {
                    Pt Z = ec_add((Pt){S->wx[w], S->wy[w], 0}, (Pt){S->Rx[q], S->Ry[q], 0}, p, c);
                    if (Z.inf) {
                        int q2 = (q + 1) & (R_POOL - 1);
                        x3 = S->Rx[q2]; y3 = S->Ry[q2]; a3 = S->Ra[q2]; b3 = S->Rb[q2];
                    } else {
                        x3 = Z.x; y3 = Z.y;
                        canon_state(&y3, &a3, &b3, p, r);
                    }
                }
                S->wx[w] = x3; S->wy[w] = y3; S->wa[w] = a3; S->wb[w] = b3;
                S->depth[w] = 0;
                S->hist_x[w][0] = x3;
            }
        }

        // Harvest finished sessions and refill slots
        for (int s = 0; s < S_BATCH; s++) {
            Session *S = &slots[s];
            if (!S->active && S->sid >= 0) {
                agg->attempted++;
                if (S->solved) agg->verified++;
                else agg->censored++;
                agg->normal_additions += S->normal_steps;
                agg->restarts += S->restarts;
                uint64_t elig_s[13] = {0};
                uint64_t suf = 0;
                for (int L = 12; L >= 1; L--) {
                    suf += S->depth_cnt[L];
                    elig_s[L] = suf;
                    agg->eligible[L] += suf;
                    agg->events[L] += S->events[L];
                }
                if (wit_out != NULL && S->sid < wit_max) {
                    Witness *W = &wit_out[S->sid];
                    W->cid = C->cid; W->sid = S->sid;
                    W->solved = (uint8_t)S->solved;
                    W->secret_n = S->secret_n; W->cand_n = S->cand_n;
                    W->normal_steps = S->normal_steps; W->restarts = S->restarts;
                    memcpy(W->events, S->events, sizeof(S->events));
                    memcpy(W->eligible, elig_s, sizeof(elig_s));
                }
                if (next_sid < sid_hi) {
                    init_session(S, C, J, next_sid++);
                } else {
                    S->sid = -1;
                    n_active_sess--;
                }
            }
        }
    }

    for (int s = 0; s < S_BATCH; s++) dp_free(&slots[s].dp);
}

// Parallel task dispatcher: split each curve's sessions into chunks of 40 sessions for 20-core balancing
typedef struct {
    int cid, sid_lo, sid_hi;
} Chunk;

static Curve g_curves[10];
static int g_J = 64;
static int g_sess_per_curve = 100;
static int g_wit_per_curve = 10;
static Chunk *g_chunks = NULL;
static int g_n_chunks = 0;
static int g_next_chunk = 0;
static CurveAgg g_aggs[10];
static Witness *g_wits = NULL; // [10 * g_wit_per_curve]
static pthread_mutex_t g_mtx = PTHREAD_MUTEX_INITIALIZER;

static void *worker_fn(void *arg) {
    (void)arg;
    for (;;) {
        int id;
        pthread_mutex_lock(&g_mtx);
        id = g_next_chunk++;
        pthread_mutex_unlock(&g_mtx);
        if (id >= g_n_chunks) break;

        Chunk ch = g_chunks[id];
        CurveAgg local;
        memset(&local, 0, sizeof(local));
        local.cid = ch.cid;
        Witness *wptr = (ch.sid_lo < g_wit_per_curve) ? &g_wits[ch.cid * g_wit_per_curve] : NULL;
        run_curve_chunk(&g_curves[ch.cid], g_J, ch.sid_lo, ch.sid_hi, &local, wptr, g_wit_per_curve);

        pthread_mutex_lock(&g_mtx);
        CurveAgg *A = &g_aggs[ch.cid];
        A->attempted += local.attempted;
        A->verified += local.verified;
        A->censored += local.censored;
        A->normal_additions += local.normal_additions;
        A->restarts += local.restarts;
        for (int L = 1; L <= 12; L++) {
            A->events[L] += local.events[L];
            A->eligible[L] += local.eligible[L];
        }
        pthread_mutex_unlock(&g_mtx);
    }
    return NULL;
}

static void load_curves(const char *path) {
    FILE *fp = fopen(path, "r");
    if (!fp) { perror("curves"); exit(1); }
    char line[256];
    while (fgets(line, sizeof(line), fp)) {
        if (line[0] == '#' || line[0] == '\n') continue;
        int cid;
        unsigned long long c, p, b, r, px, py;
        if (sscanf(line, "%d %llu %llu %llu %llu %llu %llu", &cid, &c, &p, &b, &r, &px, &py) == 7) {
            g_curves[cid] = (Curve){cid, c, p, b, r, px, py};
        }
    }
    fclose(fp);
}

// Audit helper: run exactly n_rounds rounds (n_rounds * 16 normal steps) of one session and print exact state & counters
static void run_audit_trace(const Curve *C, int J, int sid, int n_rounds) {
    uint64_t p = C->p, c = C->c, r = C->r;
    uint32_t jmask = (uint32_t)(J - 1);
    Session S;
    dp_init(&S.dp, 4096);
    init_session(&S, C, J, sid);
    for (int rd = 0; rd < n_rounds; rd++) {
        for (int w = 0; w < W_WALKERS; w++) {
            uint32_t j = jump_index(S.wx[w], jmask);
            Pt Z = ec_add((Pt){S.wx[w], S.wy[w], 0}, (Pt){S.Gx[j], S.Gy[j], 0}, p, c);
            uint64_t a3 = addmod(S.wa[w], S.Ga[j], r);
            uint64_t b3 = addmod(S.wb[w], S.Gb[j], r);
            S.normal_steps++;
            if (Z.inf) {
                int q = (int)(sm64_next(&S.rng) & (R_POOL - 1));
                S.wx[w] = S.Rx[q]; S.wy[w] = S.Ry[q]; S.wa[w] = S.Ra[q]; S.wb[w] = S.Rb[q];
                S.depth[w] = 0; S.hist_x[w][0] = S.wx[w]; S.restarts++;
                continue;
            }
            canon_state(&Z.y, &a3, &b3, p, r);
            S.wx[w] = Z.x; S.wy[w] = Z.y; S.wa[w] = a3; S.wb[w] = b3;
            uint32_t d = S.depth[w] + 1U;
            S.depth[w] = d;
            uint32_t maxL = d < 12U ? d : 12U;
            S.depth_cnt[maxL]++;
            int hit_lag = 0;
            for (uint32_t L = 1; L <= maxL; L++) {
                if (Z.x == S.hist_x[w][(d - L) & 15U]) { hit_lag = (int)L; break; }
            }
            if (hit_lag) {
                S.events[hit_lag]++;
                S.restarts++;
                int q = (int)(sm64_next(&S.rng) & (R_POOL - 1));
                Pt RZ = ec_add((Pt){S.wx[w], S.wy[w], 0}, (Pt){S.Rx[q], S.Ry[q], 0}, p, c);
                uint64_t ra = addmod(S.wa[w], S.Ra[q], r);
                uint64_t rb = addmod(S.wb[w], S.Rb[q], r);
                if (RZ.inf) {
                    int q2 = (q + 1) & (R_POOL - 1);
                    S.wx[w] = S.Rx[q2]; S.wy[w] = S.Ry[q2]; S.wa[w] = S.Ra[q2]; S.wb[w] = S.Rb[q2];
                } else {
                    canon_state(&RZ.y, &ra, &rb, p, r);
                    S.wx[w] = RZ.x; S.wy[w] = RZ.y; S.wa[w] = ra; S.wb[w] = rb;
                }
                S.depth[w] = 0;
                S.hist_x[w][0] = S.wx[w];
            } else {
                S.hist_x[w][d & 15U] = Z.x;
            }
        }
    }
    uint64_t xsum = 0;
    for (int w = 0; w < W_WALKERS; w++) xsum ^= sm64_mix(S.wx[w] ^ (uint64_t)w);
    uint64_t elig[13] = {0}, suf = 0;
    for (int L = 12; L >= 1; L--) { suf += S.depth_cnt[L]; elig[L] = suf; }
    printf("AUDIT cid=%d J=%d sid=%d rounds=%d secret=%llu steps=%llu restarts=%llu ev2=%llu ev4=%llu el2=%llu el12=%llu xhash=%llu\n",
           C->cid, J, sid, n_rounds, (unsigned long long)S.secret_n,
           (unsigned long long)S.normal_steps, (unsigned long long)S.restarts,
           (unsigned long long)S.events[2], (unsigned long long)S.events[4],
           (unsigned long long)elig[2], (unsigned long long)elig[12],
           (unsigned long long)xsum);
    dp_free(&S.dp);
}

int main(int argc, char **argv) {
    if (argc >= 3 && strcmp(argv[1], "audit") == 0) {
        load_curves(argv[2]);
        for (int cid = 0; cid < 5; cid++) {
            run_audit_trace(&g_curves[cid], 64, 0, 200);
        }
        run_audit_trace(&g_curves[0], 32, 0, 200);
        return 0;
    }
    if (argc < 6) {
        fprintf(stderr, "Usage: %s <curves.txt> <J> <sess_per_curve> <threads> <out_prefix> [sid_start]\n", argv[0]);
        return 1;
    }
    load_curves(argv[1]);
    g_J = atoi(argv[2]);
    g_sess_per_curve = atoi(argv[3]);
    int n_threads = atoi(argv[4]);
    const char *prefix = argv[5];
    int sid_start = (argc >= 7) ? atoi(argv[6]) : 0;

    memset(g_aggs, 0, sizeof(g_aggs));
    for (int i = 0; i < 10; i++) g_aggs[i].cid = i;
    g_wits = (Witness*)calloc((size_t)(10 * g_wit_per_curve), sizeof(Witness));

    int chunk_sz = 80;
    int max_chunks = 10 * ((g_sess_per_curve + chunk_sz - 1) / chunk_sz);
    g_chunks = (Chunk*)malloc((size_t)max_chunks * sizeof(Chunk));
    g_n_chunks = 0;
    for (int off = 0; off < g_sess_per_curve; off += chunk_sz) {
        int lo = sid_start + off;
        int hi = sid_start + off + chunk_sz;
        if (hi > sid_start + g_sess_per_curve) hi = sid_start + g_sess_per_curve;
        for (int cid = 0; cid < 10; cid++) {
            g_chunks[g_n_chunks++] = (Chunk){cid, lo, hi};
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

    uint64_t tot_att = 0, tot_ver = 0, tot_cen = 0, tot_norm = 0, tot_rst = 0;
    uint64_t tot_ev[13] = {0}, tot_el[13] = {0};
    for (int i = 0; i < 10; i++) {
        tot_att += g_aggs[i].attempted;
        tot_ver += g_aggs[i].verified;
        tot_cen += g_aggs[i].censored;
        tot_norm += g_aggs[i].normal_additions;
        tot_rst += g_aggs[i].restarts;
        for (int L = 1; L <= 12; L++) {
            tot_ev[L] += g_aggs[i].events[L];
            tot_el[L] += g_aggs[i].eligible[L];
        }
    }

    printf("DONE J=%d solves=%llu/%llu censored=%llu norm_adds=%llu restarts=%llu adds/solve=%.0f elapsed=%.2fs rate=%.2fM_adds/s\n",
           g_J, (unsigned long long)tot_ver, (unsigned long long)tot_att, (unsigned long long)tot_cen,
           (unsigned long long)tot_norm, (unsigned long long)tot_rst,
           (double)tot_norm / (double)tot_att, dt, (double)(tot_norm + tot_rst) / (dt * 1e6));

    static const double pred[7] = {0, 1.0, 0.5, 1.0, 3.375, 15.5, 88.4375};
    for (int k = 1; k <= 6; k++) {
        int L = 2 * k;
        double Jk = 1.0;
        for (int t = 0; t < k; t++) Jk *= (double)g_J;
        double ck = 2.0 * Jk * (double)tot_ev[L] / (double)tot_el[L];
        printf("  k=%d lag=%2d events=%12llu eligible=%14llu c_k=%9.4f pred=%8.4f ratio=%.4f (odd lag %2d events=%llu)\n",
               k, L, (unsigned long long)tot_ev[L], (unsigned long long)tot_el[L],
               ck, pred[k], ck / pred[k], L - 1, (unsigned long long)tot_ev[L - 1]);
    }

    // Write per-curve aggregates TSV
    char path[512];
    snprintf(path, sizeof(path), "%s.agg.tsv", prefix);
    FILE *f = fopen(path, "w");
    fprintf(f, "cid\tattempted\tverified\tcensored\tnormal_additions\trestarts");
    for (int L = 1; L <= 12; L++) fprintf(f, "\tev%d", L);
    for (int L = 1; L <= 12; L++) fprintf(f, "\tel%d", L);
    fprintf(f, "\n");
    for (int i = 0; i < 10; i++) {
        CurveAgg *A = &g_aggs[i];
        fprintf(f, "%d\t%llu\t%llu\t%llu\t%llu\t%llu",
                A->cid, (unsigned long long)A->attempted, (unsigned long long)A->verified,
                (unsigned long long)A->censored, (unsigned long long)A->normal_additions,
                (unsigned long long)A->restarts);
        for (int L = 1; L <= 12; L++) fprintf(f, "\t%llu", (unsigned long long)A->events[L]);
        for (int L = 1; L <= 12; L++) fprintf(f, "\t%llu", (unsigned long long)A->eligible[L]);
        fprintf(f, "\n");
    }
    fclose(f);

    // Write witness sessions TSV (100 verified sessions: 10 per curve)
    snprintf(path, sizeof(path), "%s.wits.tsv", prefix);
    f = fopen(path, "w");
    fprintf(f, "cid\tsid\tsolved\tsecret_n\tcand_n\tnormal_steps\trestarts\tev2\tev4\tev6\tev8\tev10\tev12\tel2\tel10\tel12\n");
    for (int i = 0; i < 10 * g_wit_per_curve; i++) {
        Witness *W = &g_wits[i];
        fprintf(f, "%d\t%d\t%u\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\n",
                W->cid, W->sid, W->solved, (unsigned long long)W->secret_n, (unsigned long long)W->cand_n,
                (unsigned long long)W->normal_steps, (unsigned long long)W->restarts,
                (unsigned long long)W->events[2], (unsigned long long)W->events[4],
                (unsigned long long)W->events[6], (unsigned long long)W->events[8],
                (unsigned long long)W->events[10], (unsigned long long)W->events[12],
                (unsigned long long)W->eligible[2], (unsigned long long)W->eligible[10],
                (unsigned long long)W->eligible[12]);
    }
    fclose(f);

    free(g_chunks);
    free(g_wits);
    return 0;
}
