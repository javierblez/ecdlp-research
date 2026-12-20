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
    int gid, bits;
    uint64_t p, r, b, px, py;
} Curve;

typedef struct {
    uint64_t x, y;
    int inf;
} Pt;

static inline uint64_t add_m(uint64_t a, uint64_t b, uint64_t m) {
    uint64_t s = a + b;
    if (s >= m || s < a) s -= m;
    return s;
}
static inline uint64_t sub_m(uint64_t a, uint64_t b, uint64_t m) {
    return (a >= b) ? (a - b) : (a + m - b);
}
static inline uint64_t mul_m(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)(((u128)a * b) % m);
}
static uint64_t inv_m(uint64_t a, uint64_t m) {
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

static Pt ec_add(Pt A, Pt B, uint64_t p) {
    if (A.inf) return B;
    if (B.inf) return A;
    if (A.x == B.x) {
        if (add_m(A.y, B.y, p) == 0) { Pt O = {0,0,1}; return O; }
        uint64_t num = mul_m(3, mul_m(A.x, A.x, p), p);
        uint64_t den = add_m(A.y, A.y, p);
        uint64_t lam = mul_m(num, inv_m(den, p), p);
        uint64_t x3 = sub_m(sub_m(mul_m(lam, lam, p), A.x, p), B.x, p);
        uint64_t y3 = sub_m(mul_m(lam, sub_m(A.x, x3, p), p), A.y, p);
        Pt R = {x3, y3, 0}; return R;
    } else {
        uint64_t num = sub_m(B.y, A.y, p);
        uint64_t den = sub_m(B.x, A.x, p);
        uint64_t lam = mul_m(num, inv_m(den, p), p);
        uint64_t x3 = sub_m(sub_m(mul_m(lam, lam, p), A.x, p), B.x, p);
        uint64_t y3 = sub_m(mul_m(lam, sub_m(A.x, x3, p), p), A.y, p);
        Pt R = {x3, y3, 0}; return R;
    }
}

static Pt ec_neg(Pt A, uint64_t p) {
    if (A.inf) return A;
    Pt R = {A.x, A.y ? (p - A.y) : 0, 0};
    return R;
}

static Pt ec_mul(uint64_t k, Pt P, uint64_t p) {
    Pt R = {0,0,1}, A = P;
    while (k) {
        if (k & 1) R = ec_add(R, A, p);
        A = ec_add(A, A, p);
        k >>= 1;
    }
    return R;
}

/* Open-addressing hash table for BSGS and DB=0 Pollard rho */
typedef struct {
    uint64_t x, y;
    uint64_t a, b;
    uint32_t gen;
} Slot;

typedef struct {
    Slot *slots;
    uint32_t mask;
    uint32_t gen;
} HTable;

static void ht_init(HTable *ht, int bits) {
    uint32_t sz = 1u << bits;
    ht->slots = (Slot *)calloc(sz, sizeof(Slot));
    ht->mask = sz - 1u;
    ht->gen = 1;
}
static void ht_clear(HTable *ht) {
    ht->gen++;
    if (ht->gen == 0) {
        memset(ht->slots, 0, (ht->mask + 1u) * sizeof(Slot));
        ht->gen = 1;
    }
}
static inline uint64_t pt_key(Pt P) {
    return P.inf ? 0xdeadbeefcafebabeULL : mix64(P.x ^ (P.y * 0x9e3779b97f4a7c15ULL));
}

/* BSGS on base P, target Q, order r, search space size L (0..L-1), max group ops budget */
/* Counts exact EC operations: b baby evaluations + giant evaluations up to hit. */
typedef struct {
    int found;
    uint64_t val;
    uint64_t ops;
} GroupRes;

static GroupRes bsgs_bounded(HTable *ht, Pt P, Pt Q, uint64_t p, uint64_t L, uint64_t budget) {
    GroupRes res = {0, 0, 0};
    if (budget < 2 || L == 0) return res;
    uint64_t b = budget / 2;
    uint64_t g = budget - b;
    uint64_t sq = (uint64_t)ceil(sqrt((double)L));
    if (b > sq) b = sq;
    if (b < 1) b = 1;
    uint64_t max_g = (L + b - 1) / b;
    if (g > max_g) g = max_g;
    if (g < 1) g = 1;

    ht_clear(ht);
    Pt cur = {0, 0, 1};
    uint64_t ops = 0;
    for (uint64_t i = 0; i < b; i++) {
        uint32_t idx = (uint32_t)(pt_key(cur) & ht->mask);
        while (ht->slots[idx].gen == ht->gen) idx = (idx + 1) & ht->mask;
        ht->slots[idx].x = cur.x;
        ht->slots[idx].y = cur.inf ? UINT64_MAX : cur.y;
        ht->slots[idx].a = i;
        ht->slots[idx].gen = ht->gen;
        ops++;
        if (i + 1 < b) cur = ec_add(cur, P, p);
    }
    /* Stride = -[b]P = -(cur + P) */
    Pt bP = ec_add(cur, P, p);
    Pt neg_bP = ec_neg(bP, p);
    Pt G = Q;
    for (uint64_t j = 0; j < g; j++) {
        ops++;
        uint32_t idx = (uint32_t)(pt_key(G) & ht->mask);
        uint64_t gy = G.inf ? UINT64_MAX : G.y;
        while (ht->slots[idx].gen == ht->gen) {
            if (ht->slots[idx].x == G.x && ht->slots[idx].y == gy) {
                uint64_t cand = j * b + ht->slots[idx].a;
                if (cand < L) {
                    res.found = 1;
                    res.val = cand;
                    res.ops = ops;
                    return res;
                }
            }
            idx = (idx + 1) & ht->mask;
        }
        if (j + 1 < g) G = ec_add(G, neg_bP, p);
    }
    res.ops = ops;
    return res;
}

/* Exact birthday-collision Pollard rho (J=32 r-adding walk, DB=0 full storage for r <= 2^25) */
static GroupRes rho_bounded(HTable *ht, const Curve *c, Pt P, Pt Q, uint64_t budget, uint64_t seed) {
    GroupRes res = {0, 0, 0};
    if (budget < 2) return res;
    uint64_t rng = seed;
    uint64_t p = c->p, r = c->r;
    uint64_t ja[32], jb[32];
    Pt JM[32];
    for (int j = 0; j < 32; j++) {
        ja[j] = splitmix64(&rng) % r;
        jb[j] = splitmix64(&rng) % r;
        JM[j] = ec_add(ec_mul(ja[j], P, p), ec_mul(jb[j], Q, p), p);
    }
    uint64_t salt = splitmix64(&rng);
    ht_clear(ht);

    uint64_t a = splitmix64(&rng) % r;
    uint64_t b = (splitmix64(&rng) % (r - 1)) + 1;
    Pt W = ec_add(ec_mul(a, P, p), ec_mul(b, Q, p), p);
    uint64_t ops = 0;

    while (ops < budget) {
        uint64_t key = pt_key(W);
        uint32_t idx = (uint32_t)(key & ht->mask);
        uint64_t wy = W.inf ? UINT64_MAX : W.y;
        int hit = 0;
        while (ht->slots[idx].gen == ht->gen) {
            if (ht->slots[idx].x == W.x && ht->slots[idx].y == wy) {
                hit = 1;
                uint64_t a1 = ht->slots[idx].a, b1 = ht->slots[idx].b;
                if (b1 != b) {
                    uint64_t num = sub_m(a1, a, r);
                    uint64_t den = sub_m(b, b1, r);
                    uint64_t k = mul_m(num, inv_m(den, r), r);
                    Pt chk = ec_mul(k, P, p);
                    if (!chk.inf && chk.x == Q.x && chk.y == Q.y) {
                        res.found = 1;
                        res.val = k;
                        res.ops = ops + 1;
                        return res;
                    }
                }
                /* Fruitless collision: reseed walk */
                a = splitmix64(&rng) % r;
                b = (splitmix64(&rng) % (r - 1)) + 1;
                W = ec_add(ec_mul(a, P, p), ec_mul(b, Q, p), p);
                break;
            }
            idx = (idx + 1) & ht->mask;
        }
        ops++;
        if (!hit) {
            ht->slots[idx].x = W.x;
            ht->slots[idx].y = wy;
            ht->slots[idx].a = a;
            ht->slots[idx].b = b;
            ht->slots[idx].gen = ht->gen;
            uint32_t j = (uint32_t)(mix64((W.inf ? 0 : W.x) ^ salt) & 31u);
            W = ec_add(W, JM[j], p);
            a = add_m(a, ja[j], r);
            b = add_m(b, jb[j], r);
        }
    }
    res.ops = ops;
    return res;
}

/* Exact 128-bit CRT combination for coprime moduli */
static void crt_combine(u128 *cur_a, u128 *cur_M, uint64_t rem_i, uint64_t r_i) {
    u128 M = *cur_M;
    u128 a = *cur_a;
    uint64_t m_mod = (uint64_t)(M % r_i);
    uint64_t a_mod = (uint64_t)(a % r_i);
    uint64_t diff = sub_m(rem_i, a_mod, r_i);
    uint64_t k = mul_m(diff, inv_m(m_mod, r_i), r_i);
    *cur_a = a + M * (u128)k;
    *cur_M = M * (u128)r_i;
}

/* Verify recovered n against ALL curves 0..n_curves-1 */
static int verify_all(const Curve *cs, int n_curves, const Pt *Qs, uint64_t n_rec) {
    for (int i = 0; i < n_curves; i++) {
        Pt P = {cs[i].px, cs[i].py, 0};
        Pt chk = ec_mul(n_rec % cs[i].r, P, cs[i].p);
        if (chk.inf != Qs[i].inf || chk.x != Qs[i].x || chk.y != Qs[i].y) return 0;
    }
    return 1;
}

/* Optimal water-filling BSGS split over subset gids[0..k-1] */
static void waterfill_bsgs(const Curve *cs, const int *gids, int k, uint64_t T, uint64_t *out) {
    uint64_t cap[6];
    int done[6] = {0};
    for (int i = 0; i < k; i++) {
        uint64_t sq = (uint64_t)ceil(sqrt((double)cs[gids[i]].r));
        cap[i] = 2 * sq;
        out[i] = 0;
    }
    uint64_t rem = T;
    while (rem > 0) {
        int act = 0;
        for (int i = 0; i < k; i++) if (!done[i]) act++;
        if (act == 0) break;
        uint64_t share = rem / (uint64_t)act;
        if (share == 0) {
            for (int i = 0; i < k && rem > 0; i++) {
                if (!done[i]) { out[i]++; rem--; if (out[i] >= cap[i]) done[i] = 1; }
            }
            break;
        }
        int capped_any = 0;
        for (int i = 0; i < k; i++) {
            if (done[i]) continue;
            if (out[i] + share >= cap[i]) {
                rem -= (cap[i] - out[i]);
                out[i] = cap[i];
                done[i] = 1;
                capped_any = 1;
            }
        }
        if (!capped_any) {
            for (int i = 0; i < k; i++) {
                if (!done[i]) { out[i] += share; rem -= share; }
            }
            for (int i = 0; i < k && rem > 0; i++) {
                if (!done[i] && out[i] < cap[i]) { out[i]++; rem--; }
            }
            break;
        }
    }
}

/* Optimal static non-adaptive rho split over subset gids[0..k-1] maximizing prod (1 - exp(-t^2/(2r))) */
static void opt_na_rho_split(const Curve *cs, const int *gids, int k, uint64_t T, uint64_t *out) {
    /* Coordinate ascent in steps of 1 from proportional sqrt(r) init */
    double sr[6], sum_sr = 0.0;
    for (int i = 0; i < k; i++) { sr[i] = sqrt((double)cs[gids[i]].r); sum_sr += sr[i]; }
    uint64_t used = 0;
    for (int i = 0; i < k; i++) {
        out[i] = (uint64_t)llround((double)T * sr[i] / sum_sr);
        used += out[i];
    }
    while (used < T) { out[k-1]++; used++; }
    while (used > T) { if (out[k-1] > 0) { out[k-1]--; used--; } else { out[0]--; used--; } }

    auto double obj = 0.0;
    for (int iter = 0; iter < 5000; iter++) {
        /* marginal d/dt log(1 - exp(-t^2/(2r))) = (t/r) / (exp(t^2/(2r)) - 1) */
        int best_add = -1, best_sub = -1;
        double max_gain = -1e30, min_loss = 1e30;
        for (int i = 0; i < k; i++) {
            double r = (double)cs[gids[i]].r;
            double t = (double)out[i];
            double p0 = (t <= 1.0) ? 1e-18 : -expm1(-t*t/(2.0*r));
            double t1 = t + 1.0;
            double p1 = -expm1(-t1*t1/(2.0*r));
            double g = log(p1) - log(p0);
            if (g > max_gain) { max_gain = g; best_add = i; }
            if (out[i] > 2) {
                double tm = t - 1.0;
                double pm = -expm1(-tm*tm/(2.0*r));
                double l = log(p0) - log(pm);
                if (l < min_loss) { min_loss = l; best_sub = i; }
            }
        }
        if (best_add >= 0 && best_sub >= 0 && best_add != best_sub && max_gain > min_loss + 1e-12) {
            out[best_add]++; out[best_sub]--;
        } else break;
    }
    (void)obj;
}

typedef struct {
    int exp_id;    /* 0..10 */
    int n_bits;    /* 48 or 64 */
    int n_curves;  /* 4 or 6 */
    int strat;     /* strategy code */
    uint64_t budget;
    int trial;
    uint64_t ops_used;
    int solved_groups;
    int recovered;
    int verified_all;
} Trial;

static Curve curves[6];
static Trial trials[8000];
static int n_trials = 0;
static int next_trial = 0;
static pthread_mutex_t mtx = PTHREAD_MUTEX_INITIALIZER;

/* Strategy codes:
   0: 48-bit BSGS optimal water-fill on {0,1,2}
   1: 48-bit BSGS uniform on {0,1,2,3}
   2: 48-bit BSGS Partial-CRT {0,1} + Residual BSGS on {2}
   3: 48-bit Rho adaptive smallest-first {0,1,2}
   4: 48-bit Rho non-adaptive optimal split {0,1,2}
   5: 48-bit Rho uniform on {0,1,2,3}
   6: 64-bit BSGS optimal water-fill on {0,1,2,3}
   7: 64-bit BSGS Partial-CRT {0,1,2} + Residual BSGS on {3}
   8: 64-bit Rho adaptive smallest-first {0,1,2,3}
   9: 64-bit Rho non-adaptive optimal split {0,1,2,3}
  10: 64-bit BSGS uniform on {0..5}
  11: 64-bit FULL uncapped Partial-CRT {0,1,2} + Residual BSGS {3}
  12: 64-bit FULL uncapped Full-CRT BSGS {0,1,2,3}
  13: 64-bit FULL uncapped Adaptive Rho {0,1,2,3}
  14: 64-bit FULL uncapped Largest-First BSGS {5,4,3}
*/

static void run_one_trial(HTable *ht, Trial *tr) {
    uint64_t rng = mix64(0x2344202600000000ULL ^ ((uint64_t)tr->n_bits << 24) ^ ((uint64_t)tr->budget << 8) ^ (uint64_t)tr->trial);
    u128 N_lim = (tr->n_bits == 48) ? ((u128)1 << 48) : ((u128)1 << 64);
    uint64_t n_true = splitmix64(&rng);
    if (tr->n_bits == 48) n_true &= ((1ULL << 48) - 1ULL);

    Pt Qs[6];
    for (int i = 0; i < tr->n_curves; i++) {
        Pt P = {curves[i].px, curves[i].py, 0};
        Qs[i] = ec_mul(n_true % curves[i].r, P, curves[i].p);
    }

    u128 cur_a = 0, cur_M = 1;
    uint64_t ops = 0;
    int sg = 0;
    int rec = 0;
    uint64_t n_rec = 0;

    int st = tr->strat;
    if (st == 0 || st == 6 || st == 12) {
        /* Optimal water-filling BSGS on {0..k-1} */
        int k = (st == 0) ? 3 : 4;
        int gids[4] = {0, 1, 2, 3};
        uint64_t alloc[6];
        uint64_t B = (st == 12) ? 100000ULL : tr->budget;
        waterfill_bsgs(curves, gids, k, B, alloc);
        for (int i = 0; i < k; i++) {
            Pt P = {curves[i].px, curves[i].py, 0};
            GroupRes gr = bsgs_bounded(ht, P, Qs[i], curves[i].p, curves[i].r, alloc[i]);
            ops += gr.ops;
            if (gr.found) { crt_combine(&cur_a, &cur_M, gr.val, curves[i].r); sg++; }
        }
        if (cur_M >= N_lim) { n_rec = (uint64_t)cur_a; rec = (n_rec == n_true); }
    } else if (st == 1 || st == 10) {
        /* Uniform BSGS on all n_curves */
        int M = tr->n_curves;
        uint64_t per = tr->budget / (uint64_t)M;
        uint64_t extra = tr->budget % (uint64_t)M;
        for (int i = 0; i < M; i++) {
            uint64_t bi = per + ((uint64_t)i < extra ? 1 : 0);
            Pt P = {curves[i].px, curves[i].py, 0};
            GroupRes gr = bsgs_bounded(ht, P, Qs[i], curves[i].p, curves[i].r, bi);
            ops += gr.ops;
            if (gr.found) { crt_combine(&cur_a, &cur_M, gr.val, curves[i].r); sg++; }
        }
        if (cur_M >= N_lim) { n_rec = (uint64_t)cur_a; rec = (n_rec == n_true); }
    } else if (st == 2 || st == 7 || st == 11) {
        /* Partial-CRT on {0..k-1} + Residual BSGS on {k} */
        int k = (st == 2) ? 2 : 3;
        int gids[3] = {0, 1, 2};
        uint64_t B = (st == 11) ? 100000ULL : tr->budget;
        /* Compute residual range size M_rem = ceil(N / prod_{i<k} r_i) */
        u128 prod_k = 1;
        for (int i = 0; i < k; i++) prod_k *= curves[i].r;
        uint64_t M_rem = (uint64_t)((N_lim + prod_k - 1) / prod_k);
        uint64_t res_cap = 2 * (uint64_t)ceil(sqrt((double)M_rem));
        /* Allocate full cap to small groups first or waterfill across k+1 virtual groups */
        uint64_t alloc[4];
        uint64_t cap[4];
        for (int i = 0; i < k; i++) cap[i] = 2 * (uint64_t)ceil(sqrt((double)curves[i].r));
        cap[k] = res_cap;
        /* Waterfill over k+1 components */
        int done[4] = {0};
        for (int i = 0; i <= k; i++) alloc[i] = 0;
        uint64_t rem = B;
        while (rem > 0) {
            int act = 0;
            for (int i = 0; i <= k; i++) if (!done[i]) act++;
            if (act == 0) break;
            uint64_t sh = rem / (uint64_t)act;
            if (sh == 0) {
                for (int i = 0; i <= k && rem > 0; i++) if (!done[i]) { alloc[i]++; rem--; if (alloc[i] >= cap[i]) done[i] = 1; }
                break;
            }
            int capped = 0;
            for (int i = 0; i <= k; i++) {
                if (!done[i] && alloc[i] + sh >= cap[i]) { rem -= (cap[i] - alloc[i]); alloc[i] = cap[i]; done[i] = 1; capped = 1; }
            }
            if (!capped) {
                for (int i = 0; i <= k; i++) if (!done[i]) { alloc[i] += sh; rem -= sh; }
                for (int i = 0; i <= k && rem > 0; i++) if (!done[i] && alloc[i] < cap[i]) { alloc[i]++; rem--; }
                break;
            }
        }
        int all_k = 1;
        for (int i = 0; i < k; i++) {
            Pt P = {curves[i].px, curves[i].py, 0};
            GroupRes gr = bsgs_bounded(ht, P, Qs[i], curves[i].p, curves[i].r, alloc[i]);
            ops += gr.ops;
            if (gr.found) { crt_combine(&cur_a, &cur_M, gr.val, curves[i].r); sg++; }
            else all_k = 0;
        }
        if (all_k && ops < B) {
            /* Residual BSGS on curve k: Q' = Q_k - [cur_a mod r_k]P_k, P' = [cur_M mod r_k]P_k */
            uint64_t rk = curves[k].r, pk = curves[k].p;
            Pt Pk = {curves[k].px, curves[k].py, 0};
            Pt aPk = ec_mul((uint64_t)(cur_a % rk), Pk, pk);
            Pt Qp = ec_add(Qs[k], ec_neg(aPk, pk), pk);
            Pt Pp = ec_mul((uint64_t)(cur_M % rk), Pk, pk);
            uint64_t rem_b = (st == 11) ? res_cap : (B - ops);
            GroupRes gr = bsgs_bounded(ht, Pp, Qp, pk, M_rem, rem_b);
            ops += gr.ops;
            if (gr.found) {
                u128 cand = cur_a + cur_M * (u128)gr.val;
                if (cand < N_lim) { n_rec = (uint64_t)cand; rec = (n_rec == n_true); sg++; }
            }
        }
        (void)gids;
    } else if (st == 3 || st == 8 || st == 13) {
        /* Adaptive smallest-first Pollard rho on {0..k-1} */
        int k = (st == 3) ? 3 : 4;
        uint64_t B = (st == 13) ? 500000ULL : tr->budget;
        uint64_t rem = B;
        for (int i = 0; i < k && rem >= 2; i++) {
            Pt P = {curves[i].px, curves[i].py, 0};
            uint64_t rseed = splitmix64(&rng);
            GroupRes gr = rho_bounded(ht, &curves[i], P, Qs[i], rem, rseed);
            ops += gr.ops;
            rem = (gr.ops >= rem) ? 0 : (rem - gr.ops);
            if (gr.found) {
                crt_combine(&cur_a, &cur_M, gr.val, curves[i].r);
                sg++;
                if (cur_M >= N_lim) break;
            }
        }
        if (cur_M >= N_lim) { n_rec = (uint64_t)cur_a; rec = (n_rec == n_true); }
    } else if (st == 4 || st == 9) {
        /* Non-adaptive optimal fixed-split Pollard rho on {0..k-1} */
        int k = (st == 4) ? 3 : 4;
        int gids[4] = {0, 1, 2, 3};
        uint64_t alloc[6];
        opt_na_rho_split(curves, gids, k, tr->budget, alloc);
        for (int i = 0; i < k; i++) {
            Pt P = {curves[i].px, curves[i].py, 0};
            uint64_t rseed = splitmix64(&rng);
            GroupRes gr = rho_bounded(ht, &curves[i], P, Qs[i], alloc[i], rseed);
            ops += gr.ops;
            if (gr.found) { crt_combine(&cur_a, &cur_M, gr.val, curves[i].r); sg++; }
        }
        if (cur_M >= N_lim) { n_rec = (uint64_t)cur_a; rec = (n_rec == n_true); }
    } else if (st == 5) {
        /* Uniform Pollard rho on {0..3} */
        int M = 4;
        uint64_t per = tr->budget / (uint64_t)M;
        uint64_t extra = tr->budget % (uint64_t)M;
        for (int i = 0; i < M; i++) {
            uint64_t bi = per + ((uint64_t)i < extra ? 1 : 0);
            Pt P = {curves[i].px, curves[i].py, 0};
            uint64_t rseed = splitmix64(&rng);
            GroupRes gr = rho_bounded(ht, &curves[i], P, Qs[i], bi, rseed);
            ops += gr.ops;
            if (gr.found) { crt_combine(&cur_a, &cur_M, gr.val, curves[i].r); sg++; }
        }
        if (cur_M >= N_lim) { n_rec = (uint64_t)cur_a; rec = (n_rec == n_true); }
    } else if (st == 14) {
        /* Largest-first baseline BSGS on {E_5(32), E_4(28), E_3(24)} — note r_5 * r_4 = 2^{59.7} < 2^64, need E_3 too! */
        int gids[3] = {5, 4, 3};
        for (int idx = 0; idx < 3; idx++) {
            int i = gids[idx];
            Pt P = {curves[i].px, curves[i].py, 0};
            uint64_t cap = 2 * (uint64_t)ceil(sqrt((double)curves[i].r)) + 4;
            GroupRes gr = bsgs_bounded(ht, P, Qs[i], curves[i].p, curves[i].r, cap);
            ops += gr.ops;
            if (gr.found) { crt_combine(&cur_a, &cur_M, gr.val, curves[i].r); sg++; }
        }
        if (cur_M >= N_lim) { n_rec = (uint64_t)cur_a; rec = (n_rec == n_true); }
    }

    tr->ops_used = ops;
    tr->solved_groups = sg;
    tr->recovered = rec;
    tr->verified_all = rec ? verify_all(curves, tr->n_curves, Qs, n_rec) : 0;
}

static void *worker(void *arg) {
    (void)arg;
    HTable ht;
    ht_init(&ht, 18); /* 262,144 slots — fits 61,503 baby steps for E_5(32-bit) at 23% load! */
    while (1) {
        pthread_mutex_lock(&mtx);
        int idx = next_trial++;
        pthread_mutex_unlock(&mtx);
        if (idx >= n_trials) break;
        run_one_trial(&ht, &trials[idx]);
    }
    free(ht.slots);
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "Usage: %s curves.txt out.csv\n", argv[0]); return 1; }
    FILE *fc = fopen(argv[1], "r");
    if (!fc) { perror("curves"); return 1; }
    for (int i = 0; i < 6; i++) {
        if (fscanf(fc, "%d %d %llu %llu %llu %llu %llu",
            &curves[i].gid, &curves[i].bits,
            (unsigned long long *)&curves[i].p, (unsigned long long *)&curves[i].r,
            (unsigned long long *)&curves[i].b, (unsigned long long *)&curves[i].px,
            (unsigned long long *)&curves[i].py) != 7) {
            fprintf(stderr, "Bad curve row %d\n", i); return 1;
        }
    }
    fclose(fc);

    const int NT = 100;
    /* 48-bit BSGS strategies 0,1,2 */
    const uint64_t b48_bsgs[6] = {1000, 1500, 2000, 2500, 3050, 3600};
    for (int s = 0; s <= 2; s++)
        for (int bi = 0; bi < 6; bi++)
            for (int t = 0; t < NT; t++)
                trials[n_trials++] = (Trial){s, 48, 4, s, b48_bsgs[bi], t, 0,0,0,0};

    /* 48-bit Rho strategies 3,4,5 */
    const uint64_t b48_rho[6] = {1200, 1800, 2400, 3200, 4200, 5500};
    for (int s = 3; s <= 5; s++)
        for (int bi = 0; bi < 6; bi++)
            for (int t = 0; t < NT; t++)
                trials[n_trials++] = (Trial){s, 48, 4, s, b48_rho[bi], t, 0,0,0,0};

    /* 64-bit budget-ladder strategies 6,7,8,9,10 */
    const uint64_t b64[6] = {2500, 4500, 6500, 8500, 10600, 14000};
    for (int s = 6; s <= 10; s++)
        for (int bi = 0; bi < 6; bi++)
            for (int t = 0; t < NT; t++)
                trials[n_trials++] = (Trial){s, 64, 6, s, b64[bi], t, 0,0,0,0};

    /* 64-bit full-recovery uncapped benchmarks 11,12,13,14 */
    for (int s = 11; s <= 14; s++)
        for (int t = 0; t < NT; t++)
            trials[n_trials++] = (Trial){s, 64, 6, s, 0, t, 0,0,0,0};

    fprintf(stderr, "Running %d multi-group ECDLP trials on 12 threads...\n", n_trials);
    pthread_t th[12];
    for (int i = 0; i < 12; i++) pthread_create(&th[i], NULL, worker, NULL);
    for (int i = 0; i < 12; i++) pthread_join(th[i], NULL);

    FILE *fo = fopen(argv[2], "w");
    if (!fo) { perror("out"); return 1; }
    fprintf(fo, "strat,n_bits,budget,trial,ops_used,solved_groups,recovered,verified_all\n");
    int tot_rec = 0, tot_ver = 0;
    for (int i = 0; i < n_trials; i++) {
        Trial *tr = &trials[i];
        tot_rec += tr->recovered;
        tot_ver += tr->verified_all;
        fprintf(fo, "%d,%d,%llu,%d,%llu,%d,%d,%d\n",
            tr->strat, tr->n_bits, (unsigned long long)tr->budget, tr->trial,
            (unsigned long long)tr->ops_used, tr->solved_groups, tr->recovered, tr->verified_all);
    }
    fclose(fo);
    fprintf(stderr, "Done: %d trials, %d recovered, %d verified_all\n", n_trials, tot_rec, tot_ver);
    return (tot_rec == tot_ver) ? 0 : 2;
}
