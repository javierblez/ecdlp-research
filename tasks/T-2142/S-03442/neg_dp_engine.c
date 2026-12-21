#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>

/*
 * Clean-room, no-peer-code multithreaded C engine for T-2113 (D-05):
 * 44-bit prime-field short-Weierstrass A=2 negation-map DP Pollard rho.
 *   - W=64 lockstep walkers with 64-wide Montgomery batch inversion
 *   - 64-bit Montgomery field arithmetic (p < 2^63)
 *   - J=256 jump steps per table, m tables assigned by (walker mod m)
 *   - Exact lags 2..16 cycle detector (ring buffer size 32)
 *   - Escape rule: emode=0 deterministic index+1, emode=1 random index
 *   - Configurable esc_max (4 = S-02649/S-02699 rule; 16 = escape all lags 2..16)
 *   - Configurable det_mode (0 = (h(rx)+1)&255 class-functional; 1 = (last_idx+1)&255)
 *   - Trail cap = 40 * 2^DB additions per walker (reset on DP hit)
 *   - Longest-first job scheduling across threads to eliminate tail stragglers
 */

typedef unsigned __int128 u128;

static inline uint64_t splitmix64(uint64_t *state) {
    uint64_t z = (*state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static inline uint64_t hash_x(uint64_t rx) {
    uint64_t z = rx;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

typedef struct {
    uint64_t p;
    uint64_t ninv;   /* -p^{-1} mod 2^64 */
    uint64_t r2;     /* 2^128 mod p */
    uint64_t one;    /* 2^64 mod p */
    uint64_t a_m;    /* curve coeff a in Mont form */
    uint64_t b_m;    /* curve coeff b in Mont form */
    uint64_t r;      /* prime subgroup order */
} MontCtx;

static inline uint64_t mont_redc(u128 t, uint64_t p, uint64_t ninv) {
    uint64_t m = (uint64_t)t * ninv;
    u128 u = (t + (u128)m * (u128)p) >> 64;
    uint64_t res = (uint64_t)u;
    if (res >= p) res -= p;
    return res;
}

static inline uint64_t mont_mul(uint64_t a, uint64_t b, uint64_t p, uint64_t ninv) {
    return mont_redc((u128)a * (u128)b, p, ninv);
}

static inline uint64_t mont_add(uint64_t a, uint64_t b, uint64_t p) {
    uint64_t s = a + b;
    return (s >= p) ? (s - p) : s;
}

static inline uint64_t mont_sub(uint64_t a, uint64_t b, uint64_t p) {
    return (a >= b) ? (a - b) : (a + p - b);
}

static inline uint64_t mont_to(uint64_t x, const MontCtx *mc) {
    return mont_mul(x % mc->p, mc->r2, mc->p, mc->ninv);
}

static inline uint64_t mont_from(uint64_t x, const MontCtx *mc) {
    return mont_redc((u128)x, mc->p, mc->ninv);
}

static uint64_t mod_pow64(uint64_t base, uint64_t exp, uint64_t mod) {
    uint64_t res = 1 % mod;
    base %= mod;
    while (exp > 0) {
        if (exp & 1) res = (uint64_t)(((u128)res * (u128)base) % mod);
        base = (uint64_t)(((u128)base * (u128)base) % mod);
        exp >>= 1;
    }
    return res;
}

static inline uint64_t mod_inv64(uint64_t a, uint64_t mod) {
    return mod_pow64(a, mod - 2, mod);
}

static inline uint64_t mont_inv(uint64_t a, const MontCtx *mc) {
    uint64_t x = mont_from(a, mc);
    uint64_t xi = mod_inv64(x, mc->p);
    return mont_to(xi, mc);
}

static void mont_init(MontCtx *mc, uint64_t p, uint64_t a, uint64_t b, uint64_t r) {
    mc->p = p;
    mc->r = r;
    uint64_t inv = 1;
    for (int i = 0; i < 6; i++) inv *= 2 - p * inv;
    mc->ninv = (uint64_t)(0ULL - inv);
    mc->one = (uint64_t)(((u128)1 << 64) % p);
    mc->r2 = (uint64_t)(((u128)mc->one * (u128)mc->one) % p);
    mc->a_m = mont_to(a, mc);
    mc->b_m = mont_to(b, mc);
}

static inline uint64_t r_add(uint64_t a, uint64_t b, uint64_t r) {
    uint64_t s = a + b;
    return (s >= r) ? (s - r) : s;
}

static inline uint64_t r_sub(uint64_t a, uint64_t b, uint64_t r) {
    return (a >= b) ? (a - b) : (a + r - b);
}

static inline uint64_t r_neg(uint64_t a, uint64_t r) {
    return (a == 0) ? 0 : (r - a);
}

typedef struct {
    uint64_t x, y; /* Montgomery form */
    int inf;
} ECPt;

static ECPt ec_add_single(ECPt P, ECPt Q, const MontCtx *mc) {
    if (P.inf) return Q;
    if (Q.inf) return P;
    uint64_t p = mc->p, ninv = mc->ninv;
    uint64_t lam;
    if (P.x == Q.x) {
        if (mont_add(P.y, Q.y, p) == 0) {
            ECPt O = {0, 0, 1};
            return O;
        }
        uint64_t xx = mont_mul(P.x, P.x, p, ninv);
        uint64_t num = mont_add(mont_add(mont_add(xx, xx, p), xx, p), mc->a_m, p);
        uint64_t den = mont_add(P.y, P.y, p);
        lam = mont_mul(num, mont_inv(den, mc), p, ninv);
    } else {
        uint64_t num = mont_sub(Q.y, P.y, p);
        uint64_t den = mont_sub(Q.x, P.x, p);
        lam = mont_mul(num, mont_inv(den, mc), p, ninv);
    }
    uint64_t x3 = mont_sub(mont_sub(mont_mul(lam, lam, p, ninv), P.x, p), Q.x, p);
    uint64_t y3 = mont_sub(mont_mul(lam, mont_sub(P.x, x3, p), p, ninv), P.y, p);
    ECPt R = {x3, y3, 0};
    return R;
}

static ECPt ec_mul_single(uint64_t k, ECPt P, const MontCtx *mc) {
    k %= mc->r;
    ECPt res = {0, 0, 1};
    ECPt cur = P;
    while (k > 0) {
        if (k & 1) res = ec_add_single(res, cur, mc);
        cur = ec_add_single(cur, cur, mc);
        k >>= 1;
    }
    return res;
}

typedef struct {
    uint64_t key; /* raw_x + 1, or 0 for empty */
    uint64_t a;
    uint64_t b;
} DPEntry;

typedef struct {
    DPEntry *tab;
    size_t mask;
    size_t count;
    size_t cap;
} DPTable;

static void dp_init(DPTable *t, size_t pow2_size) {
    t->cap = (size_t)1 << pow2_size;
    t->mask = t->cap - 1;
    t->count = 0;
    t->tab = (DPEntry *)calloc(t->cap, sizeof(DPEntry));
}

static void dp_free(DPTable *t) {
    free(t->tab);
    t->tab = NULL;
}

static void dp_grow(DPTable *t) {
    size_t ncap = t->cap * 2;
    DPEntry *ntab = (DPEntry *)calloc(ncap, sizeof(DPEntry));
    size_t nmask = ncap - 1;
    for (size_t i = 0; i < t->cap; i++) {
        if (t->tab[i].key != 0) {
            uint64_t h = (t->tab[i].key * 0x9e3779b97f4a7c15ULL) >> 32;
            size_t pos = h & nmask;
            while (ntab[pos].key != 0) pos = (pos + 1) & nmask;
            ntab[pos] = t->tab[i];
        }
    }
    free(t->tab);
    t->tab = ntab;
    t->cap = ncap;
    t->mask = nmask;
}

static inline int dp_insert_or_hit(DPTable *t, uint64_t raw_x, uint64_t a, uint64_t b,
                                   uint64_t *oa, uint64_t *ob) {
    if ((t->count + 1) * 10 >= t->cap * 7) dp_grow(t);
    uint64_t k = raw_x + 1ULL;
    size_t pos = ((k * 0x9e3779b97f4a7c15ULL) >> 32) & t->mask;
    while (t->tab[pos].key != 0) {
        if (t->tab[pos].key == k) {
            *oa = t->tab[pos].a;
            *ob = t->tab[pos].b;
            return 1;
        }
        pos = (pos + 1) & t->mask;
    }
    t->tab[pos].key = k;
    t->tab[pos].a = a;
    t->tab[pos].b = b;
    t->count++;
    return 0;
}

#define W_WALK 64
#define J_TAB 256
#define HIST_SZ 32
#define HIST_MASK 31
#define MAX_LAG 16

typedef struct {
    int id;
    int curve_idx;
    int target_idx;
    int m;
    int db;
    int emode;      /* 0 = det index+1, 1 = random */
    uint64_t p, a, b, r, px, py, secret;
    uint64_t seed_jump;
    uint64_t seed_walk;
    uint64_t max_adds;
    /* outputs */
    uint64_t total_adds;
    uint64_t recovered_k;
    uint64_t escapes;
    uint64_t cap_restarts;
    uint64_t dp_hits;
    uint64_t useless_hits;
    uint64_t lag5_16_hits;
    int solved;
    /* runtime options */
    int esc_max;
    int det_mode;
    int trace_steps;
    uint64_t cap_mult;
} Job;

static void run_job(Job *jb) {
    MontCtx mc;
    mont_init(&mc, jb->p, jb->a, jb->b, jb->r);
    uint64_t p = mc.p, r = mc.r, ninv = mc.ninv;
    uint64_t half_p = p >> 1;

    ECPt P = { mont_to(jb->px, &mc), mont_to(jb->py, &mc), 0 };
    ECPt Q = ec_mul_single(jb->secret, P, &mc);

    int m = jb->m;
    ECPt *jpt = (ECPt *)malloc(sizeof(ECPt) * (size_t)m * J_TAB);
    uint64_t *ja = (uint64_t *)malloc(sizeof(uint64_t) * (size_t)m * J_TAB);
    uint64_t *jb_c = (uint64_t *)malloc(sizeof(uint64_t) * (size_t)m * J_TAB);
    uint64_t rng_j = jb->seed_jump;
    for (int g = 0; g < m; g++) {
        for (int i = 0; i < J_TAB; i++) {
            uint64_t da = 1ULL + (splitmix64(&rng_j) % (r - 1ULL));
            uint64_t db_s = 1ULL + (splitmix64(&rng_j) % (r - 1ULL));
            ECPt pt = ec_add_single(ec_mul_single(da, P, &mc), ec_mul_single(db_s, Q, &mc), &mc);
            while (pt.inf) {
                da = 1ULL + (splitmix64(&rng_j) % (r - 1ULL));
                pt = ec_add_single(ec_mul_single(da, P, &mc), ec_mul_single(db_s, Q, &mc), &mc);
            }
            size_t off = (size_t)g * J_TAB + (size_t)i;
            jpt[off] = pt;
            ja[off] = da;
            jb_c[off] = db_s;
        }
    }

    uint64_t rng_w = jb->seed_walk;
    uint64_t wx[W_WALK], wy[W_WALK];
    uint64_t wa[W_WALK], wb[W_WALK];
    uint64_t wrawx[W_WALK];
    /* Store linear 16-deep recent x array for fast branchless/vectorized lag 2..16 check,
     * where h[0] = x_{t-1}, h[1] = x_{t-2}, ..., h[15] = x_{t-16} (WAIT: let's use ring buffer
     * of size 32 so writes are O(1) and check lags 2..16 cleanly!) */
    uint64_t hist[W_WALK][HIST_SZ];
    int hlen[W_WALK], hpos[W_WALK];
    int last_idx[W_WALK];
    uint64_t tlen[W_WALK];
    uint64_t dp_mask = (jb->db == 0) ? 0ULL : (((uint64_t)1 << jb->db) - 1ULL);
    uint64_t trail_cap = jb->cap_mult * ((uint64_t)1 << jb->db);

    for (int w = 0; w < W_WALK; w++) {
        uint64_t a0 = 1ULL + (splitmix64(&rng_w) % (r - 1ULL));
        uint64_t b0 = 1ULL + (splitmix64(&rng_w) % (r - 1ULL));
        ECPt pt = ec_add_single(ec_mul_single(a0, P, &mc), ec_mul_single(b0, Q, &mc), &mc);
        uint64_t rx = mont_from(pt.x, &mc);
        uint64_t ry = mont_from(pt.y, &mc);
        if (ry > half_p) {
            pt.y = mont_sub(0, pt.y, p);
            a0 = r_neg(a0, r);
            b0 = r_neg(b0, r);
        }
        wx[w] = pt.x; wy[w] = pt.y;
        wa[w] = a0; wb[w] = b0;
        wrawx[w] = rx;
        hlen[w] = 1; hpos[w] = 0;
        hist[w][0] = rx;
        last_idx[w] = 0;
        tlen[w] = 0;
    }

    DPTable dpt;
    dp_init(&dpt, 12);

    uint64_t total_adds = 0, escapes = 0, cap_restarts = 0, dp_hits = 0, useless_hits = 0;
    uint64_t lag5_16_hits = 0;
    uint64_t rec_k = 0;
    int solved = 0;
    int emode = jb->emode;
    int esc_max = jb->esc_max;
    int det_mode = jb->det_mode;
    int trace_left = jb->trace_steps;
    int m_mask = m - 1;
    int m_pow2 = ((m & m_mask) == 0);

    uint64_t dx[W_WALK], prod[W_WALK], inv_arr[W_WALK];
    uint64_t spx[W_WALK], spy[W_WALK], sa_arr[W_WALK], sb_arr[W_WALK];
    int slow[W_WALK];

    while (!solved && total_adds < jb->max_adds) {
        for (int w = 0; w < W_WALK; w++) {
            uint64_t rx = wrawx[w];
            int lim = hlen[w] - 1;
            if (lim > MAX_LAG) lim = MAX_LAG;
            int lag = 0;
            int hp = hpos[w];
            const uint64_t *hw = hist[w];
            /* Exact lags 2..lim: x_{t-l} is at hw[(hp - l) & 31] */
            for (int l = 2; l <= lim; l++) {
                if (hw[(hp - l) & HIST_MASK] == rx) {
                    lag = l;
                    break;
                }
            }
            int hz_idx = (int)(hash_x(rx) & (J_TAB - 1));
            int idx = hz_idx;
            if (lag >= 2 && lag <= esc_max) {
                escapes++;
                if (emode == 0) {
                    idx = ((det_mode & 1) == 0) ? ((hz_idx + 1) & (J_TAB - 1))
                                                : ((last_idx[w] + 1) & (J_TAB - 1));
                } else {
                    idx = (int)(splitmix64(&rng_w) & (J_TAB - 1));
                }
                if (det_mode < 2) {
                    /* Reset history on escape (modes 0, 1) */
                    hlen[w] = 1;
                    hpos[w] = 0;
                    hist[w][0] = rx;
                }
            } else if (lag > esc_max) {
                /* Detected lag in (esc_max+1)..16; S-02649/S-02699 rule does NOT escape it */
                lag5_16_hits++;
            }
            last_idx[w] = idx;
            int g = m_pow2 ? (w & m_mask) : (w % m);
            size_t off = (size_t)g * J_TAB + (size_t)idx;
            uint64_t sx = jpt[off].x;
            uint64_t sy = jpt[off].y;
            spx[w] = sx;
            spy[w] = sy;
            sa_arr[w] = ja[off];
            sb_arr[w] = jb_c[off];
            if (wx[w] == sx) {
                slow[w] = 1;
                dx[w] = mc.one;
            } else {
                slow[w] = 0;
                dx[w] = mont_sub(sx, wx[w], p);
            }
            if (trace_left > 0 && w == 0) {
                fprintf(stderr, "T w=0 rx=%llu ry=%llu a=%llu b=%llu lag=%d idx=%d\n",
                        (unsigned long long)rx,
                        (unsigned long long)mont_from(wy[w], &mc),
                        (unsigned long long)wa[w],
                        (unsigned long long)wb[w],
                        lag, idx);
                trace_left--;
            }
        }

        /* 64-wide Montgomery batch inversion on dx[0..63] */
        prod[0] = dx[0];
        for (int w = 1; w < W_WALK; w++) {
            prod[w] = mont_mul(prod[w - 1], dx[w], p, ninv);
        }
        uint64_t inv_all = mont_inv(prod[W_WALK - 1], &mc);
        for (int w = W_WALK - 1; w >= 1; w--) {
            inv_arr[w] = mont_mul(inv_all, prod[w - 1], p, ninv);
            inv_all = mont_mul(inv_all, dx[w], p, ninv);
        }
        inv_arr[0] = inv_all;

        for (int w = 0; w < W_WALK; w++) {
            uint64_t nx, ny, na, nb;
            int restart = 0;
            if (!slow[w]) {
                uint64_t dy = mont_sub(spy[w], wy[w], p);
                uint64_t lam = mont_mul(dy, inv_arr[w], p, ninv);
                nx = mont_sub(mont_sub(mont_mul(lam, lam, p, ninv), wx[w], p), spx[w], p);
                ny = mont_sub(mont_mul(lam, mont_sub(wx[w], nx, p), p, ninv), wy[w], p);
                na = r_add(wa[w], sa_arr[w], r);
                nb = r_add(wb[w], sb_arr[w], r);
            } else {
                ECPt cur = {wx[w], wy[w], 0};
                ECPt sp = {spx[w], spy[w], 0};
                ECPt res = ec_add_single(cur, sp, &mc);
                if (res.inf) {
                    restart = 1;
                    nx = ny = na = nb = 0;
                } else {
                    nx = res.x; ny = res.y;
                    na = r_add(wa[w], sa_arr[w], r);
                    nb = r_add(wb[w], sb_arr[w], r);
                }
            }
            total_adds++;
            tlen[w]++;

            if (!restart) {
                uint64_t rx = mont_from(nx, &mc);
                uint64_t ry = mont_from(ny, &mc);
                if (ry > half_p) {
                    ny = mont_sub(0, ny, p);
                    na = r_neg(na, r);
                    nb = r_neg(nb, r);
                }
                wx[w] = nx; wy[w] = ny;
                wa[w] = na; wb[w] = nb;
                wrawx[w] = rx;
                int nhp = (hpos[w] + 1) & HIST_MASK;
                hpos[w] = nhp;
                hist[w][nhp] = rx;
                if (hlen[w] < 17) hlen[w]++;

                if ((rx & dp_mask) == 0ULL) {
                    dp_hits++;
                    uint64_t oa, ob;
                    if (dp_insert_or_hit(&dpt, rx, na, nb, &oa, &ob)) {
                        if (ob != nb) {
                            uint64_t num = r_sub(oa, na, r);
                            uint64_t den = r_sub(nb, ob, r);
                            rec_k = (uint64_t)(((u128)num * (u128)mod_inv64(den, r)) % r);
                            solved = 1;
                            break;
                        } else {
                            useless_hits++;
                            restart = 1;
                        }
                    } else {
                        tlen[w] = 0;
                    }
                } else if (tlen[w] >= trail_cap) {
                    cap_restarts++;
                    restart = 1;
                }
            }

            if (restart) {
                uint64_t a0 = 1ULL + (splitmix64(&rng_w) % (r - 1ULL));
                uint64_t b0 = 1ULL + (splitmix64(&rng_w) % (r - 1ULL));
                ECPt pt = ec_add_single(ec_mul_single(a0, P, &mc), ec_mul_single(b0, Q, &mc), &mc);
                while (pt.inf) {
                    a0 = 1ULL + (splitmix64(&rng_w) % (r - 1ULL));
                    pt = ec_add_single(ec_mul_single(a0, P, &mc), ec_mul_single(b0, Q, &mc), &mc);
                }
                uint64_t rx = mont_from(pt.x, &mc);
                uint64_t ry = mont_from(pt.y, &mc);
                if (ry > half_p) {
                    pt.y = mont_sub(0, pt.y, p);
                    a0 = r_neg(a0, r);
                    b0 = r_neg(b0, r);
                }
                wx[w] = pt.x; wy[w] = pt.y;
                wa[w] = a0; wb[w] = b0;
                wrawx[w] = rx;
                hlen[w] = 1; hpos[w] = 0;
                hist[w][0] = rx;
                last_idx[w] = 0;
                tlen[w] = 0;
            }
        }
    }

    jb->total_adds = total_adds;
    jb->recovered_k = rec_k;
    jb->escapes = escapes;
    jb->cap_restarts = cap_restarts;
    jb->dp_hits = dp_hits;
    jb->useless_hits = useless_hits;
    jb->lag5_16_hits = lag5_16_hits;
    jb->solved = solved;

    dp_free(&dpt);
    free(jpt);
    free(ja);
    free(jb_c);
}

typedef struct {
    Job *jobs;
    int *order;
    int n_jobs;
    int *next;
    pthread_mutex_t *mtx;
} WArg;

static const Job *g_jobs = NULL;

static int cmp_job_desc(const void *a, const void *b) {
    const Job *ja = &g_jobs[*(const int *)a];
    const Job *jb = &g_jobs[*(const int *)b];
    /* Heuristic expected cost: (emode==1 ? (1<<db) : 1) * m */
    double wa = (ja->emode == 1 ? (double)(1ULL << ja->db) : 1.0) * (double)ja->m;
    double wb = (jb->emode == 1 ? (double)(1ULL << jb->db) : 1.0) * (double)jb->m;
    if (wa > wb) return -1;
    if (wa < wb) return 1;
    return ja->id - jb->id;
}

static void *worker(void *arg) {
    WArg *wa = (WArg *)arg;
    while (1) {
        pthread_mutex_lock(wa->mtx);
        int pos = *(wa->next);
        if (pos >= wa->n_jobs) {
            pthread_mutex_unlock(wa->mtx);
            break;
        }
        *(wa->next) = pos + 1;
        pthread_mutex_unlock(wa->mtx);
        run_job(&wa->jobs[wa->order[pos]]);
    }
    return NULL;
}

int main(int argc, char **argv) {
    int nt = (argc >= 2) ? atoi(argv[1]) : 16;
    int esc_max = (argc >= 3) ? atoi(argv[2]) : 4;
    int det_mode = (argc >= 4) ? atoi(argv[3]) : 0;
    int trace_steps = (argc >= 5) ? atoi(argv[4]) : 0;
    uint64_t cap_mult = (argc >= 6) ? strtoull(argv[5], NULL, 10) : 40ULL;
    if (nt < 1) nt = 1;
    if (nt > 32) nt = 32;

    int cap = 4096, n = 0;
    Job *jobs = (Job *)malloc(sizeof(Job) * (size_t)cap);
    Job tmp;
    while (scanf("%d %d %d %d %d %d %llu %llu %llu %llu %llu %llu %llu %llx %llx %llu",
                 &tmp.id, &tmp.curve_idx, &tmp.target_idx, &tmp.m, &tmp.db, &tmp.emode,
                 (unsigned long long *)&tmp.p, (unsigned long long *)&tmp.a,
                 (unsigned long long *)&tmp.b, (unsigned long long *)&tmp.r,
                 (unsigned long long *)&tmp.px, (unsigned long long *)&tmp.py,
                 (unsigned long long *)&tmp.secret,
                 (unsigned long long *)&tmp.seed_jump,
                 (unsigned long long *)&tmp.seed_walk,
                 (unsigned long long *)&tmp.max_adds) == 16) {
        tmp.esc_max = esc_max;
        tmp.det_mode = det_mode;
        tmp.trace_steps = trace_steps;
        tmp.cap_mult = cap_mult;
        if (n >= cap) {
            cap *= 2;
            jobs = (Job *)realloc(jobs, sizeof(Job) * (size_t)cap);
        }
        jobs[n++] = tmp;
    }

    int *order = (int *)malloc(sizeof(int) * (size_t)(n > 0 ? n : 1));
    for (int i = 0; i < n; i++) order[i] = i;
    g_jobs = jobs;
    qsort(order, (size_t)n, sizeof(int), cmp_job_desc);

    int next = 0;
    pthread_mutex_t mtx = PTHREAD_MUTEX_INITIALIZER;
    pthread_t th[32];
    WArg wa = { jobs, order, n, &next, &mtx };
    for (int t = 0; t < nt; t++) pthread_create(&th[t], NULL, worker, &wa);
    for (int t = 0; t < nt; t++) pthread_join(th[t], NULL);

    for (int i = 0; i < n; i++) {
        Job *jb = &jobs[i];
        printf("%d %d %d %d %d %d %d %llu %llu %llu %llu %llu %llu %llu\n",
               jb->id, jb->curve_idx, jb->target_idx, jb->m, jb->db, jb->emode, jb->solved,
               (unsigned long long)jb->total_adds,
               (unsigned long long)jb->recovered_k,
               (unsigned long long)jb->escapes,
               (unsigned long long)jb->cap_restarts,
               (unsigned long long)jb->dp_hits,
               (unsigned long long)jb->useless_hits,
               (unsigned long long)jb->lag5_16_hits);
    }
    free(order);
    free(jobs);
    return 0;
}
