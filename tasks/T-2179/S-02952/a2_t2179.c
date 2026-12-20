#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <pthread.h>

typedef unsigned __int128 u128;

static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static inline uint64_t mix64(uint64_t z) {
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

typedef struct {
    int cid;
    uint64_t p, r, n0, r2, one, px, py;
} Curve;

static inline uint64_t mont_redc(u128 t, uint64_t p, uint64_t n0) {
    uint64_t m = (uint64_t)t * n0;
    u128 u = (t + (u128)m * p) >> 64;
    uint64_t res = (uint64_t)u;
    if (res >= p) res -= p;
    return res;
}
static inline uint64_t mont_mul(uint64_t a, uint64_t b, uint64_t p, uint64_t n0) {
    return mont_redc((u128)a * b, p, n0);
}
static inline uint64_t mont_add(uint64_t a, uint64_t b, uint64_t p) {
    uint64_t s = a + b; if (s >= p || s < a) s -= p; return s;
}
static inline uint64_t mont_sub(uint64_t a, uint64_t b, uint64_t p) {
    return (a >= b) ? (a - b) : (a + p - b);
}
static uint64_t inv_mod(uint64_t a, uint64_t m) {
    int64_t t = 0, newt = 1;
    uint64_t r = m, newr = a % m;
    while (newr != 0) {
        uint64_t q = r / newr;
        int64_t tmp_t = t - (int64_t)q * newt; t = newt; newt = tmp_t;
        uint64_t tmp_r = r - q * newr; r = newr; newr = tmp_r;
    }
    if (t < 0) t += (int64_t)m;
    return (uint64_t)t;
}
static void curve_init(Curve *c, int cid, uint64_t p, uint64_t r, uint64_t px, uint64_t py) {
    c->cid = cid; c->p = p; c->r = r;
    uint64_t inv = 1;
    for (int i = 0; i < 6; i++) inv *= 2 - p * inv;
    c->n0 = -inv;
    u128 one = ((u128)1 << 64) % p;
    c->one = (uint64_t)one;
    c->r2 = (uint64_t)((one * one) % p);
    c->px = mont_mul(px, c->r2, p, c->n0);
    c->py = mont_mul(py, c->r2, p, c->n0);
}
static inline uint64_t to_mont(uint64_t a, const Curve *c) { return mont_mul(a, c->r2, c->p, c->n0); }
static inline uint64_t from_mont(uint64_t a, const Curve *c) { return mont_redc((u128)a, c->p, c->n0); }
static inline uint64_t add_r(uint64_t a, uint64_t b, uint64_t r) { uint64_t s = a + b; if (s >= r || s < a) s -= r; return s; }
static inline uint64_t sub_r(uint64_t a, uint64_t b, uint64_t r) { return (a >= b) ? (a - b) : (a + r - b); }
static inline uint64_t neg_r(uint64_t a, uint64_t r) { return a ? (r - a) : 0; }

typedef struct { uint64_t x, y; int inf; } Pt;

static Pt ec_add_std(Pt A, Pt B, const Curve *c) {
    if (A.inf) return B;
    if (B.inf) return A;
    uint64_t p = c->p;
    if (A.x == B.x) {
        if (mont_add(A.y, B.y, p) == 0) { Pt O = {0,0,1}; return O; }
        uint64_t x2 = mont_mul(A.x, A.x, p, c->n0);
        uint64_t num = mont_add(mont_add(x2, x2, p), x2, p);
        uint64_t den = mont_add(A.y, A.y, p);
        uint64_t inv = to_mont(inv_mod(from_mont(den, c), p), c);
        uint64_t lam = mont_mul(num, inv, p, c->n0);
        uint64_t x3 = mont_sub(mont_sub(mont_mul(lam, lam, p, c->n0), A.x, p), B.x, p);
        uint64_t y3 = mont_sub(mont_mul(lam, mont_sub(A.x, x3, p), p, c->n0), A.y, p);
        Pt R = {x3, y3, 0}; return R;
    } else {
        uint64_t num = mont_sub(B.y, A.y, p);
        uint64_t den = mont_sub(B.x, A.x, p);
        uint64_t inv = to_mont(inv_mod(from_mont(den, c), p), c);
        uint64_t lam = mont_mul(num, inv, p, c->n0);
        uint64_t x3 = mont_sub(mont_sub(mont_mul(lam, lam, p, c->n0), A.x, p), B.x, p);
        uint64_t y3 = mont_sub(mont_mul(lam, mont_sub(A.x, x3, p), p, c->n0), A.y, p);
        Pt R = {x3, y3, 0}; return R;
    }
}

static Pt ec_mul_std(uint64_t k, Pt P, const Curve *c) {
    Pt R = {0,0,1}, A = P;
    while (k) {
        if (k & 1) R = ec_add_std(R, A, c);
        A = ec_add_std(A, A, c);
        k >>= 1;
    }
    return R;
}

#define HT_BITS 19
#define HT_SIZE (1u << HT_BITS)
#define HT_MASK (HT_SIZE - 1u)
#define MAX_W 512

typedef struct {
    uint64_t x_std, a;
    int8_t b_sign, tid;
    uint8_t used;
} DpSlot;

typedef struct {
    uint64_t x, y, x_std, a;
    int8_t b_sign, tid;
    uint64_t hist[4];
    uint32_t hist_n, since_dp, trail_len, esc_off;
    uint64_t rng;
} Walker;

typedef struct {
    uint64_t adds, dps, distinct, solve_since, escapes, caps;
    int solved_all;
} SessRes;

static void reseed_walker(Walker *wk, int tid, const Curve *c, const Pt *Qs, uint64_t *rng) {
    uint64_t a = splitmix64(rng) % c->r;
    if (a == 0) a = 1;
    Pt P = {c->px, c->py, 0};
    Pt W = ec_mul_std(a, P, c);
    int8_t bs = 0;
    if (tid >= 0) {
        W = ec_add_std(W, Qs[tid], c);
        bs = 1;
    }
    if (W.inf) {
        /* Extremely rare: retry */
        a = add_r(a, 1, c->r);
        W = ec_mul_std(a, P, c);
        if (tid >= 0) W = ec_add_std(W, Qs[tid], c);
    }
    if (from_mont(W.y, c) > (c->p >> 1)) {
        W.y = c->p - W.y;
        a = neg_r(a, c->r);
        bs = -bs;
    }
    wk->x = W.x; wk->y = W.y; wk->x_std = from_mont(W.x, c);
    wk->a = a; wk->b_sign = bs; wk->tid = (int8_t)tid;
    wk->hist[0] = wk->x_std; wk->hist_n = 1;
    wk->since_dp = 0; wk->trail_len = 0; wk->esc_off = 0;
}

static SessRes run_session(
    DpSlot *ht, const Curve *c, int m, int W, int DB, int J,
    int arm, uint64_t seed
) {
    uint64_t rng = seed;
    uint64_t p = c->p, r = c->r, n0 = c->n0, half_p = p >> 1;
    uint64_t dp_mask = (1ULL << DB) - 1ULL;
    uint32_t j_mask = (uint32_t)(J - 1);
    uint32_t cap = 20u << DB;
    uint64_t salt = splitmix64(&rng);

    uint64_t k_true[16], k_found[16];
    int solved[16];
    Pt Qs[16], P = {c->px, c->py, 0};
    for (int t = 0; t < m; t++) {
        k_true[t] = (splitmix64(&rng) % (r - 2)) + 2;
        Qs[t] = ec_mul_std(k_true[t], P, c);
        solved[t] = 0; k_found[t] = 0;
    }

    uint64_t jx[4096], jy[4096], ja[4096];
    for (int j = 0; j < J; j++) {
        ja[j] = (splitmix64(&rng) % (r - 1)) + 1;
        Pt M = ec_mul_std(ja[j], P, c);
        jx[j] = M.x; jy[j] = M.y;
    }

    int nt = (int)llround((double)W / (1.0 + sqrt((double)m)));
    if (nt < 1) nt = 1;
    if (W - nt < m) nt = W - m;

    Walker wks[MAX_W];
    int t_cnt[16];
    memset(t_cnt, 0, sizeof(t_cnt));
    for (int i = 0; i < W; i++) {
        int tid = (i < nt) ? -1 : ((i - nt) % m);
        if (tid >= 0) t_cnt[tid]++;
        wks[i].rng = splitmix64(&rng);
        reseed_walker(&wks[i], tid, c, Qs, &rng);
    }

    memset(ht, 0, HT_SIZE * sizeof(DpSlot));
    uint64_t adds = 0, dps = 0, distinct = 0, escapes = 0, caps = 0, solve_since = 0;
    int rem = m;
    uint64_t max_adds = 400000000ULL;
    uint64_t dx[MAX_W], prod[MAX_W];
    int jidx[MAX_W];

    while (rem > 0 && adds < max_adds) {
        for (int i = 0; i < W; i++) {
            uint32_t base = (uint32_t)(mix64(wks[i].x_std ^ salt) & j_mask);
            uint32_t idx;
            if (wks[i].esc_off == 0) {
                idx = base;
            } else if (arm == 0) {
                idx = (base + wks[i].esc_off) & j_mask;
            } else {
                idx = (uint32_t)(splitmix64(&wks[i].rng) & j_mask);
                if (idx == base) idx = (idx + 1) & j_mask;
            }
            jidx[i] = (int)idx;
            uint64_t d = mont_sub(jx[idx], wks[i].x, p);
            if (d == 0) d = c->one;
            dx[i] = d;
        }
        prod[0] = dx[0];
        for (int i = 1; i < W; i++) prod[i] = mont_mul(prod[i-1], dx[i], p, n0);
        uint64_t inv_all = to_mont(inv_mod(from_mont(prod[W-1], c), p), c);
        for (int i = W - 1; i >= 0; i--) {
            uint64_t inv_i = (i > 0) ? mont_mul(inv_all, prod[i-1], p, n0) : inv_all;
            inv_all = mont_mul(inv_all, dx[i], p, n0);

            int idx = jidx[i];
            uint64_t nx, ny;
            if (wks[i].x == jx[idx]) {
                Pt A = {wks[i].x, wks[i].y, 0}, B = {jx[idx], jy[idx], 0};
                Pt R = ec_add_std(A, B, c);
                if (R.inf) { reseed_walker(&wks[i], wks[i].tid, c, Qs, &rng); continue; }
                nx = R.x; ny = R.y;
            } else {
                uint64_t dy = mont_sub(jy[idx], wks[i].y, p);
                uint64_t lam = mont_mul(dy, inv_i, p, n0);
                nx = mont_sub(mont_sub(mont_mul(lam, lam, p, n0), wks[i].x, p), jx[idx], p);
                ny = mont_sub(mont_mul(lam, mont_sub(wks[i].x, nx, p), p, n0), wks[i].y, p);
            }
            uint64_t na = add_r(wks[i].a, ja[idx], r);
            int8_t nbs = wks[i].b_sign;
            if (from_mont(ny, c) > half_p) {
                ny = p - ny;
                na = neg_r(na, r);
                nbs = -nbs;
            }
            uint64_t nx_std = from_mont(nx, c);
            wks[i].x = nx; wks[i].y = ny; wks[i].x_std = nx_std;
            wks[i].a = na; wks[i].b_sign = nbs;
            wks[i].since_dp++;
            wks[i].trail_len++;
            adds++;

            int in_cyc = 0;
            uint32_t hlen = wks[i].hist_n < 4 ? wks[i].hist_n : 4;
            for (uint32_t h = 0; h < hlen; h++) {
                if (wks[i].hist[h] == nx_std) { in_cyc = 1; break; }
            }
            if (in_cyc) {
                wks[i].esc_off++;
                escapes++;
            } else {
                wks[i].esc_off = 0;
            }
            wks[i].hist[wks[i].hist_n & 3] = nx_std;
            wks[i].hist_n++;

            if ((nx_std & dp_mask) == 0) {
                dps++;
                uint32_t slot = (uint32_t)(mix64(nx_std) & HT_MASK);
                int hit = 0, solved_now = 0, solved_target = -1;
                int old_tid = wks[i].tid;
                while (ht[slot].used) {
                    if (ht[slot].x_std == nx_std) {
                        hit = 1;
                        uint64_t a1 = ht[slot].a, a2 = na;
                        int8_t b1 = ht[slot].b_sign, b2 = nbs;
                        int8_t t1 = ht[slot].tid, t2 = wks[i].tid;
                        if (t1 >= 0 && solved[t1]) {
                            a1 = add_r(a1, (b1 == 1) ? k_found[t1] : neg_r(k_found[t1], r), r);
                            b1 = 0; t1 = -1;
                        }
                        if (t2 >= 0 && solved[t2]) {
                            a2 = add_r(a2, (b2 == 1) ? k_found[t2] : neg_r(k_found[t2], r), r);
                            b2 = 0; t2 = -1;
                        }
                        int target = -1;
                        uint64_t k_cand = 0;
                        if (t1 == -1 && t2 >= 0 && !solved[t2]) {
                            target = t2;
                            k_cand = (b2 == 1) ? sub_r(a1, a2, r) : sub_r(a2, a1, r);
                        } else if (t2 == -1 && t1 >= 0 && !solved[t1]) {
                            target = t1;
                            k_cand = (b1 == 1) ? sub_r(a2, a1, r) : sub_r(a1, a2, r);
                        } else if (t1 >= 0 && t1 == t2 && !solved[t1] && b1 != b2) {
                            target = t1;
                            uint64_t diff = (b1 == 1) ? sub_r(a2, a1, r) : sub_r(a1, a2, r);
                            k_cand = (diff & 1) ? ((diff + r) >> 1) : (diff >> 1);
                        }
                        if (target >= 0 && k_cand == k_true[target]) {
                            solved[target] = 1;
                            k_found[target] = k_cand;
                            rem--;
                            solved_now = 1;
                            solved_target = target;
                            if (rem == 0) {
                                solve_since = wks[i].since_dp;
                                break;
                            }
                            for (int k = 0; k < W; k++) {
                                if (wks[k].tid == target) {
                                    int best_t = -1, best_c = 1000000;
                                    for (int u = 0; u < m; u++) {
                                        if (!solved[u] && t_cnt[u] < best_c) {
                                            best_c = t_cnt[u]; best_t = u;
                                        }
                                    }
                                    t_cnt[target]--;
                                    t_cnt[best_t]++;
                                    reseed_walker(&wks[k], best_t, c, Qs, &rng);
                                }
                            }
                        }
                        break;
                    }
                    slot = (slot + 1) & HT_MASK;
                }
                if (rem == 0) break;
                if (!hit) {
                    if (distinct >= (HT_SIZE * 3) / 4) {
                        fprintf(stderr, "FATAL: HT overflow\n");
                        exit(2);
                    }
                    ht[slot].x_std = nx_std;
                    ht[slot].a = na;
                    ht[slot].b_sign = nbs;
                    ht[slot].tid = wks[i].tid;
                    ht[slot].used = 1;
                    distinct++;
                    wks[i].since_dp = 0;
                    wks[i].trail_len = 0;
                } else {
                    /* Policy 1: reseed on any DP collision (unless walker i was already reseeded above) */
                    if (!(solved_now && old_tid == solved_target)) {
                        reseed_walker(&wks[i], wks[i].tid, c, Qs, &rng);
                    }
                }
            } else if (wks[i].trail_len >= cap) {
                caps++;
                reseed_walker(&wks[i], wks[i].tid, c, Qs, &rng);
            }
        }
    }

    int verified = (rem == 0);
    if (verified) {
        for (int t = 0; t < m; t++) {
            Pt chk = ec_mul_std(k_found[t], P, c);
            if (chk.inf || chk.x != Qs[t].x || chk.y != Qs[t].y) {
                verified = 0;
                break;
            }
        }
    }
    SessRes res = {adds, dps, distinct, solve_since, escapes, caps, verified};
    return res;
}

typedef struct {
    int cid, x_idx, m, w, arm, seed_idx, DB, J;
    uint64_t seed;
    SessRes res;
} Task;

static Curve curves[20];
static Task tasks[24000];
static int n_tasks = 0;
static int next_task = 0;
static int done_tasks = 0;
static pthread_mutex_t mtx = PTHREAD_MUTEX_INITIALIZER;

static void *worker(void *arg) {
    (void)arg;
    DpSlot *ht = (DpSlot *)malloc(HT_SIZE * sizeof(DpSlot));
    if (!ht) { fprintf(stderr, "OOM\n"); exit(1); }
    while (1) {
        pthread_mutex_lock(&mtx);
        int ti = next_task++;
        pthread_mutex_unlock(&mtx);
        if (ti >= n_tasks) break;
        Task *t = &tasks[ti];
        t->res = run_session(ht, &curves[t->cid], t->m, t->w, t->DB, t->J, t->arm, t->seed);
        pthread_mutex_lock(&mtx);
        done_tasks++;
        if (done_tasks % 2000 == 0 || done_tasks == n_tasks) {
            fprintf(stderr, "[progress] %d / %d sessions done\n", done_tasks, n_tasks);
        }
        pthread_mutex_unlock(&mtx);
    }
    free(ht);
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage: %s curves.txt out.csv\n", argv[0]);
        return 1;
    }
    FILE *fc = fopen(argv[1], "r");
    if (!fc) { perror("curves"); return 1; }
    int nc = 0;
    while (nc < 20) {
        int cid; uint64_t p, r, px, py;
        if (fscanf(fc, "%d %llu %llu %llu %llu", &cid,
            (unsigned long long *)&p, (unsigned long long *)&r,
            (unsigned long long *)&px, (unsigned long long *)&py) != 5) break;
        curve_init(&curves[nc], cid, p, r, px, py);
        nc++;
    }
    fclose(fc);
    if (nc != 20) { fprintf(stderr, "Expected 20 curves, got %d\n", nc); return 1; }

    const int DB = 10;
    const int Js[4] = {1024, 256, 64, 16}; /* x = 0.5, 2.0, 8.0, 32.0 */
    const int ms[5] = {1, 2, 4, 8, 16};
    const int ws[5][4] = {
        {20, 40, 80, 120},
        {20, 60, 120, 180},
        {20, 80, 160, 240},
        {40, 120, 240, 360},
        {40, 160, 320, 480}
    };
    const int seeds_per_curve[4][5] = {
        {16, 10, 6, 6, 6},
        {16, 10, 6, 6, 6},
        {16, 10, 6, 6, 6},
        {1,  1,  1, 1, 1}
    };

    for (int xi = 0; xi < 4; xi++) {
        for (int mi = 0; mi < 5; mi++) {
            int m = ms[mi];
            for (int wi = 0; wi < 4; wi++) {
                int w = ws[mi][wi];
                for (int cid = 0; cid < 20; cid++) {
                    for (int si = 0; si < seeds_per_curve[xi][mi]; si++) {
                        uint64_t base_seed = mix64(
                            0x2179202600000000ULL ^
                            ((uint64_t)xi << 24) ^ ((uint64_t)mi << 20) ^
                            ((uint64_t)wi << 16) ^ ((uint64_t)cid << 8) ^ (uint64_t)si
                        );
                        for (int arm = 0; arm < 2; arm++) {
                            Task t;
                            t.cid = cid; t.x_idx = xi; t.m = m; t.w = w;
                            t.arm = arm; t.seed_idx = si; t.DB = DB; t.J = Js[xi];
                            t.seed = base_seed;
                            tasks[n_tasks++] = t;
                        }
                    }
                }
            }
        }
    }
    fprintf(stderr, "Launching %d sessions on 12 threads...\n", n_tasks);
    pthread_t th[12];
    for (int i = 0; i < 12; i++) pthread_create(&th[i], NULL, worker, NULL);
    for (int i = 0; i < 12; i++) pthread_join(th[i], NULL);

    FILE *fo = fopen(argv[2], "w");
    if (!fo) { perror("out"); return 1; }
    fprintf(fo, "cid,x_idx,m,w,arm,seed_idx,adds,dps,distinct,solve_since,escapes,caps,solved_all\n");
    int ok = 0;
    for (int i = 0; i < n_tasks; i++) {
        Task *t = &tasks[i];
        ok += t->res.solved_all;
        fprintf(fo, "%d,%d,%d,%d,%d,%d,%llu,%llu,%llu,%llu,%llu,%llu,%d\n",
            t->cid, t->x_idx, t->m, t->w, t->arm, t->seed_idx,
            (unsigned long long)t->res.adds,
            (unsigned long long)t->res.dps,
            (unsigned long long)t->res.distinct,
            (unsigned long long)t->res.solve_since,
            (unsigned long long)t->res.escapes,
            (unsigned long long)t->res.caps,
            t->res.solved_all);
    }
    fclose(fo);
    fprintf(stderr, "Done: %d / %d verified sessions written to %s\n", ok, n_tasks, argv[2]);
    return (ok == n_tasks) ? 0 : 2;
}
