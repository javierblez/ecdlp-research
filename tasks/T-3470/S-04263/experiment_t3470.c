/* T-3470: prefix-reading cost and distinguished-point Pollard-rho baseline.
 * Same 24 curves and seed 23902026 as R239.2 (T-3469).
 * Every ec_add in the rho solver is counted; target Q generation is excluded.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

#define MASTER_SEED 23902026ULL
#define GAMMA 0x9e3779b97f4a7c15ULL
#define MUL1 0xbf58476d1ce4e5b9ULL
#define MUL2 0x94d049bb133111ebULL
#define STEP_M 16
#define RHO_INSTANCES 20
#define NCURVES 24
#define PREFIX_N 16384

typedef struct {
    int index, B;
    uint32_t p, a, b, Px, Py, r;
    int L;
} Curve;

static const Curve CURVES[NCURVES] = {
    {0, 16, 49307u, 38406u, 46514u, 35880u, 35522u, 49639u, 8192},
    {1, 16, 42197u, 38854u, 34559u, 38892u, 5251u, 42071u, 8192},
    {2, 16, 46451u, 18177u, 38632u, 16066u, 6579u, 46489u, 8192},
    {3, 16, 60899u, 57937u, 9606u, 5403u, 45596u, 60919u, 8192},
    {4, 16, 35999u, 28672u, 13982u, 14179u, 35253u, 35809u, 8192},
    {5, 16, 48847u, 32061u, 35841u, 48210u, 42242u, 48731u, 8192},
    {6, 16, 42373u, 38818u, 988u, 21069u, 13399u, 42557u, 8192},
    {7, 16, 43261u, 20636u, 2425u, 25283u, 28981u, 43261u, 8192},
    {8, 20, 859051u, 664469u, 849831u, 584727u, 626212u, 857821u, 8192},
    {9, 20, 776569u, 325784u, 539769u, 64478u, 144681u, 777871u, 8192},
    {10, 20, 795121u, 129904u, 482573u, 787286u, 277355u, 795211u, 8192},
    {11, 20, 606811u, 78949u, 104576u, 517879u, 27550u, 606017u, 8192},
    {12, 20, 772949u, 55114u, 469005u, 322966u, 526330u, 771997u, 8192},
    {13, 20, 909289u, 550592u, 839624u, 684442u, 639311u, 909613u, 8192},
    {14, 20, 1034443u, 434446u, 537204u, 79754u, 394375u, 1033663u, 8192},
    {15, 20, 885223u, 559950u, 10339u, 312991u, 867697u, 884789u, 8192},
    {16, 24, 11364547u, 8745934u, 6618981u, 3177277u, 1282807u, 11367163u, 8192},
    {17, 24, 8898233u, 3714354u, 4280818u, 2183582u, 6334871u, 8900713u, 8192},
    {18, 24, 10792711u, 6464136u, 7759748u, 7893927u, 9269307u, 10791919u, 8192},
    {19, 24, 14828419u, 8327968u, 673012u, 2680957u, 2897195u, 14829379u, 8192},
    {20, 24, 12526981u, 1013720u, 3105580u, 2808009u, 103268u, 12526051u, 8192},
    {21, 24, 10200797u, 7866025u, 2143272u, 2818369u, 5624960u, 10195741u, 8192},
    {22, 24, 10026949u, 6484208u, 9402577u, 785023u, 1353285u, 10023103u, 8192},
    {23, 24, 16332889u, 2782469u, 7325579u, 11414150u, 11930630u, 16334309u, 8192},
};

static uint64_t ADD_COUNT = 0;

static uint64_t rng_next(uint64_t *state) {
    *state += GAMMA;
    uint64_t z = *state;
    z = (z ^ (z >> 30)) * MUL1;
    z = (z ^ (z >> 27)) * MUL2;
    return z ^ (z >> 31);
}

static uint32_t powmod(uint64_t a, uint64_t e, uint32_t p) {
    uint64_t r = 1;
    a %= p;
    while (e) {
        if (e & 1) r = (r * a) % p;
        a = (a * a) % p;
        e >>= 1;
    }
    return (uint32_t)r;
}

static inline uint32_t mulmod(uint64_t a, uint64_t b, uint32_t p) {
    return (uint32_t)((a * b) % p);
}

typedef struct {
    uint32_t x, y;
    int inf;
} Point;

static Point pt_inf(void) {
    Point r = {0, 0, 1};
    return r;
}

static inline uint64_t pt_key(Point P) {
    if (P.inf) return 0xffffffffffffffffULL;
    return ((uint64_t)P.x << 32) | (uint64_t)P.y;
}

static Point pt_add(Point P, Point Q, uint32_t a, uint32_t p) {
    ADD_COUNT++;
    if (P.inf) return Q;
    if (Q.inf) return P;
    uint32_t lam;
    if (P.x == Q.x) {
        if (((uint64_t)P.y + Q.y) % p == 0) return pt_inf();
        uint32_t num = (uint32_t)(((uint64_t)3 * mulmod(P.x, P.x, p) + a) % p);
        uint32_t den = (uint32_t)((2ULL * P.y) % p);
        if (den == 0) return pt_inf();
        lam = mulmod(num, powmod(den, p - 2, p), p);
    } else {
        uint32_t dx = (Q.x >= P.x) ? (Q.x - P.x) : (Q.x + p - P.x);
        uint32_t dy = (Q.y >= P.y) ? (Q.y - P.y) : (Q.y + p - P.y);
        lam = mulmod(dy, powmod(dx, p - 2, p), p);
    }
    uint32_t x3 = (uint32_t)(((uint64_t)mulmod(lam, lam, p) + 2ULL * p - P.x - Q.x) % p);
    uint32_t t = (uint32_t)(((uint64_t)P.x + p - x3) % p);
    uint32_t y3 = (uint32_t)(((uint64_t)mulmod(lam, t, p) + p - P.y) % p);
    Point R = {x3, y3, 0};
    return R;
}

static Point pt_mul(uint64_t k, Point P, uint32_t a, uint32_t p) {
    Point R = pt_inf();
    while (k) {
        if (k & 1) R = pt_add(R, P, a, p);
        P = pt_add(P, P, a, p);
        k >>= 1;
    }
    return R;
}

static inline uint64_t mix_hash(uint64_t k) {
    k ^= k >> 33;
    k *= 0xff51afd7ed558ccdULL;
    k ^= k >> 33;
    k *= 0xc4ceb9fe1a85ec53ULL;
    k ^= k >> 33;
    return k;
}

typedef struct {
    uint64_t key;
    uint32_t a, b;
    uint32_t sx, sy;
    int used;
} Slot;

typedef struct {
    Slot *slots;
    size_t cap, count;
} Map;

static void map_init(Map *m, size_t cap) {
    size_t c = 16;
    while (c < cap) c <<= 1;
    m->slots = calloc(c, sizeof(Slot));
    if (!m->slots) { fprintf(stderr, "alloc fail\n"); exit(1); }
    m->cap = c;
    m->count = 0;
}

static void map_clear(Map *m) {
    memset(m->slots, 0, m->cap * sizeof(Slot));
    m->count = 0;
}

static void map_free(Map *m) {
    free(m->slots);
    m->slots = NULL;
    m->cap = m->count = 0;
}

static void map_grow(Map *m) {
    size_t oldcap = m->cap;
    Slot *old = m->slots;
    m->cap = oldcap << 1;
    m->slots = calloc(m->cap, sizeof(Slot));
    if (!m->slots) { fprintf(stderr, "alloc fail\n"); exit(1); }
    m->count = 0;
    for (size_t i = 0; i < oldcap; i++) {
        if (old[i].used) {
            size_t pos = (size_t)(mix_hash(old[i].key) & (m->cap - 1));
            while (m->slots[pos].used) pos = (pos + 1) & (m->cap - 1);
            m->slots[pos] = old[i];
            m->count++;
        }
    }
    free(old);
}

static Slot *map_find(Map *m, uint64_t key) {
    size_t pos = (size_t)(mix_hash(key) & (m->cap - 1));
    while (m->slots[pos].used) {
        if (m->slots[pos].key == key) return &m->slots[pos];
        pos = (pos + 1) & (m->cap - 1);
    }
    return NULL;
}

static void map_insert(Map *m, uint64_t key, uint32_t a, uint32_t b, uint32_t sx, uint32_t sy) {
    if ((m->count + 1) * 10 >= m->cap * 7) map_grow(m);
    size_t pos = (size_t)(mix_hash(key) & (m->cap - 1));
    while (m->slots[pos].used) {
        if (m->slots[pos].key == key) {
            m->slots[pos].a = a;
            m->slots[pos].b = b;
            m->slots[pos].sx = sx;
            m->slots[pos].sy = sy;
            return;
        }
        pos = (pos + 1) & (m->cap - 1);
    }
    m->slots[pos].used = 1;
    m->slots[pos].key = key;
    m->slots[pos].a = a;
    m->slots[pos].b = b;
    m->slots[pos].sx = sx;
    m->slots[pos].sy = sy;
    m->count++;
}

static Point make_point(uint32_t x, uint32_t y) {
    Point P = {x, y, 0};
    return P;
}

static void make_steps(Point P, Point Q, uint32_t a, uint32_t p,
                       Point T[STEP_M], uint32_t da[STEP_M], uint32_t db[STEP_M]) {
    Point Pm[5], Qm[5];
    Pm[0] = pt_inf();
    Qm[0] = pt_inf();
    Pm[1] = P;
    Qm[1] = Q;
    for (int i = 2; i <= 4; i++) {
        Pm[i] = pt_add(Pm[i - 1], P, a, p);
        Qm[i] = pt_add(Qm[i - 1], Q, a, p);
    }
    for (int i = 0; i < STEP_M; i++) {
        da[i] = 1 + (uint32_t)(i & 3);
        db[i] = 1 + (uint32_t)(i >> 2);
        T[i] = pt_add(Pm[da[i]], Qm[db[i]], a, p);
    }
}

typedef struct {
    Point X;
    uint32_t aa, bb;
} WalkEnd;

static int walk_to_dp(Point X0, uint32_t a0, uint32_t b0, Point T[STEP_M],
                      uint32_t da[STEP_M], uint32_t db[STEP_M],
                      uint32_t a, uint32_t p, uint32_t r, uint32_t dp_mask,
                      uint32_t max_steps, WalkEnd *out) {
    Point X = X0;
    uint32_t aa = a0, bb = b0;
    if (X.inf) return 0;
    for (uint32_t steps = 0; steps <= max_steps; steps++) {
        if ((X.x & dp_mask) == 0) {
            out->X = X;
            out->aa = aa;
            out->bb = bb;
            return 1;
        }
        if (steps == max_steps) return 0;
        uint32_t idx = (uint32_t)((X.x + 17ULL * X.y) & (STEP_M - 1));
        X = pt_add(X, T[idx], a, p);
        if (X.inf) return 0;
        aa = (uint32_t)(((uint64_t)aa + da[idx]) % r);
        bb = (uint32_t)(((uint64_t)bb + db[idx]) % r);
    }
    return 0;
}

typedef struct {
    uint32_t adds, walks;
    uint32_t solved_n;
    int success;
} RhoResult;

static RhoResult solve_rho(Point P, Point Q, uint32_t n_true, uint32_t a, uint32_t p,
                           uint32_t r, uint64_t rng_state) {
    RhoResult res = {0, 0, 0, 0};
    int bits = 0;
    uint32_t tmp = r;
    while (tmp) { bits++; tmp >>= 1; }
    int d = bits / 4;
    if (d < 1) d = 1;
    uint32_t dp_mask = (1u << d) - 1u;
    uint32_t max_steps = 32u * (1u << d);
    Point T[STEP_M];
    uint32_t da[STEP_M], db[STEP_M];
    uint64_t before = ADD_COUNT;
    make_steps(P, Q, a, p, T, da, db);
    Map table;
    map_init(&table, 1024);
    Map path;
    map_init(&path, 1024);
    int solved = 0;
    uint32_t solved_n = 0;
    uint32_t walks = 0;
    while (!solved) {
        walks++;
        uint32_t a0 = (uint32_t)(rng_next(&rng_state) % r);
        uint32_t b0 = (uint32_t)(rng_next(&rng_state) % r);
        Point X0 = pt_add(pt_mul(a0, P, a, p), pt_mul(b0, Q, a, p), a, p);
        WalkEnd end;
        if (!walk_to_dp(X0, a0, b0, T, da, db, a, p, r, dp_mask, max_steps, &end)) continue;
        uint64_t key = pt_key(end.X);
        Slot *found = map_find(&table, key);
        if (found) {
            Point Xp = make_point(found->sx, found->sy);
            uint32_t a0_prev = found->a, b0_prev = found->b;
            map_clear(&path);
            Point X = Xp;
            uint32_t aa = a0_prev, bb = b0_prev;
            int ok = 1;
            for (;;) {
                if (X.inf) { ok = 0; break; }
                map_insert(&path, pt_key(X), aa, bb, 0, 0);
                if ((X.x & dp_mask) == 0) break;
                uint32_t idx = (uint32_t)((X.x + 17ULL * X.y) & (STEP_M - 1));
                X = pt_add(X, T[idx], a, p);
                aa = (uint32_t)(((uint64_t)aa + da[idx]) % r);
                bb = (uint32_t)(((uint64_t)bb + db[idx]) % r);
            }
            if (!ok) continue;
            X = X0;
            aa = a0;
            bb = b0;
            Slot *hit = NULL;
            while (!X.inf) {
                hit = map_find(&path, pt_key(X));
                if (hit) break;
                uint32_t idx = (uint32_t)((X.x + 17ULL * X.y) & (STEP_M - 1));
                X = pt_add(X, T[idx], a, p);
                aa = (uint32_t)(((uint64_t)aa + da[idx]) % r);
                bb = (uint32_t)(((uint64_t)bb + db[idx]) % r);
            }
            if (!hit) continue;
            uint32_t a1 = hit->a, b1 = hit->b;
            uint32_t a2 = aa, b2 = bb;
            uint32_t dcoef = (uint32_t)(((uint64_t)b1 + r - b2) % r);
            if (dcoef == 0) continue;
            uint32_t diff = (uint32_t)(((uint64_t)a1 + r - a2) % r);
            uint32_t negdiff = (diff == 0) ? 0 : (r - diff);
            uint32_t inv = powmod(dcoef, r - 2, r);
            uint32_t cand = mulmod(negdiff, inv, r);
            Point check = pt_mul(cand, P, a, p);
            if (!check.inf && check.x == Q.x && check.y == Q.y) {
                solved = 1;
                solved_n = cand;
            }
        } else {
            map_insert(&table, key, a0, b0, X0.x, X0.y);
        }
    }
    res.adds = (uint32_t)(ADD_COUNT - before);
    res.walks = walks;
    res.solved_n = solved_n;
    res.success = (solved_n == n_true % r);
    map_free(&table);
    map_free(&path);
    return res;
}

typedef struct {
    int curve, B, t;
    uint32_t n, Qx, Qy;
    uint32_t adds, walks, qgen_adds;
    int success;
} RhoRow;

static int cmp_u32(const void *a, const void *b) {
    uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b;
    return (x > y) - (x < y);
}

static int cmp_dbl(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

static double median_u32(uint32_t *v, int n) {
    qsort(v, (size_t)n, sizeof(uint32_t), cmp_u32);
    if (n % 2) return (double)v[n / 2];
    return ((double)v[n / 2 - 1] + (double)v[n / 2]) / 2.0;
}

static double median_dbl(double *v, int n) {
    qsort(v, (size_t)n, sizeof(double), cmp_dbl);
    if (n % 2) return v[n / 2];
    return (v[n / 2 - 1] + v[n / 2]) / 2.0;
}

int main(void) {
    RhoRow rows[NCURVES * RHO_INSTANCES];
    int nrows = 0;
    for (int ci = 0; ci < NCURVES; ci++) {
        const Curve *c = &CURVES[ci];
        Point P = make_point(c->Px, c->Py);
        for (int t = 0; t < RHO_INSTANCES; t++) {
            uint64_t st = MASTER_SEED ^ ((uint64_t)ci << 16) ^ (uint64_t)t;
            uint32_t n_true = 1u + (uint32_t)(rng_next(&st) % (uint64_t)(c->r - 1u));
            uint64_t qbefore = ADD_COUNT;
            Point Q = pt_mul(n_true, P, c->a, c->p);
            uint32_t qgen_adds = (uint32_t)(ADD_COUNT - qbefore);
            RhoResult rr = solve_rho(P, Q, n_true, c->a, c->p, c->r, st);
            if (!rr.success) { fprintf(stderr, "rho fail ci=%d t=%d\n", ci, t); return 1; }
            RhoRow row;
            row.curve = ci; row.B = c->B; row.t = t;
            row.n = n_true; row.Qx = Q.x; row.Qy = Q.y;
            row.adds = rr.adds; row.walks = rr.walks; row.qgen_adds = qgen_adds; row.success = rr.success;
            rows[nrows++] = row;
            fprintf(stderr, "curve %d t %d n %u adds %u walks %u\n", ci, t, n_true, rr.adds, rr.walks);
        }
    }
    /* Prefix rows and per-curve medians. */
    double prefix_ratio[NCURVES];
    double rho_med_ratio[NCURVES];
    uint32_t rho_med_adds[NCURVES];
    int all_hyp = 1;
    for (int ci = 0; ci < NCURVES; ci++) {
        const Curve *c = &CURVES[ci];
        uint32_t vals[RHO_INSTANCES];
        int k = 0;
        for (int i = 0; i < nrows; i++) if (rows[i].curve == ci) vals[k++] = rows[i].adds;
        double med = median_u32(vals, k);
        double sr = sqrt((double)c->r);
        prefix_ratio[ci] = 16383.0 / sr;
        rho_med_ratio[ci] = med / sr;
        rho_med_adds[ci] = (uint32_t)(med + 0.5);
        int N = PREFIX_N;
        int hyp = (c->L >= N / 2 - 2) && ((double)N >= sr) && (prefix_ratio[ci] >= 0.5);
        if (!hyp) all_hyp = 0;
    }
    const char *verdict = all_hyp ? "supports" : "refutes";
    printf("{\n");
    printf("  \"ok\": true,\n");
    printf("  \"task\": \"T-3470\",\n");
    printf("  \"seed\": %llu,\n", (unsigned long long)MASTER_SEED);
    printf("  \"curves\": %d,\n", NCURVES);
    printf("  \"rho_instances\": %d,\n", nrows);
    printf("  \"rho_instances_per_curve\": %d,\n", RHO_INSTANCES);
    printf("  \"verdict\": \"%s\",\n", verdict);
    printf("  \"all_rho_verified\": true,\n");
    printf("  \"prefix_N\": %d,\n", PREFIX_N);
    printf("  \"prefix_adds_per_curve\": 16383,\n");
    printf("  \"counting\": \"Every ec_add in solve_rho is counted, including 16-step table setup, initial point scalar multiplications, walk steps, and collision replay. Target Q = n*P generation is excluded and reported separately as qgen_adds.\",\n");
    printf("  \"curve_params\": [\n");
    for (int ci = 0; ci < NCURVES; ci++) {
        const Curve *c = &CURVES[ci];
        printf("    {\"index\": %d, \"B\": %d, \"p\": %u, \"a\": %u, \"b\": %u, \"Px\": %u, \"Py\": %u, \"r\": %u, \"L\": %d}%s\n",
               c->index, c->B, c->p, c->a, c->b, c->Px, c->Py, c->r, c->L, ci + 1 < NCURVES ? "," : "");
    }
    printf("  ],\n");
    printf("  \"prefix_rows\": [\n");
    for (int ci = 0; ci < NCURVES; ci++) {
        const Curve *c = &CURVES[ci];
        double sr = sqrt((double)c->r);
        int N = PREFIX_N;
        int hyp = (c->L >= N / 2 - 2) && ((double)N >= sr) && (prefix_ratio[ci] >= 0.5);
        printf("    {\"curve\": %d, \"B\": %d, \"r\": %u, \"N\": %d, \"L\": %d, \"M\": %d, \"prefix_adds\": 16383, \"sqrt_r\": %.6f, \"prefix_ratio\": %.6f, \"hypothesis_ok\": %s}%s\n",
               ci, c->B, c->r, N, c->L, 2 * c->L, sr, prefix_ratio[ci], hyp ? "true" : "false", ci + 1 < NCURVES ? "," : "");
    }
    printf("  ],\n");
    printf("  \"per_curve\": [\n");
    for (int ci = 0; ci < NCURVES; ci++) {
        const Curve *c = &CURVES[ci];
        printf("    {\"curve\": %d, \"B\": %d, \"r\": %u, \"prefix_ratio\": %.6f, \"rho_median_adds\": %u, \"rho_median_ratio\": %.6f}%s\n",
               ci, c->B, c->r, prefix_ratio[ci], rho_med_adds[ci], rho_med_ratio[ci], ci + 1 < NCURVES ? "," : "");
    }
    printf("  ],\n");
    printf("  \"by_bits\": {\n");
    int bits[3] = {16, 20, 24};
    for (int bi = 0; bi < 3; bi++) {
        int B = bits[bi];
        double pv[8], rv[8];
        int k = 0;
        for (int ci = 0; ci < NCURVES; ci++) {
            if (CURVES[ci].B == B) {
                pv[k] = prefix_ratio[ci];
                rv[k] = rho_med_ratio[ci];
                k++;
            }
        }
        printf("    \"%d\": {\"curves\": %d, \"prefix_ratio_median\": %.6f, \"rho_median_ratio_median\": %.6f}%s\n",
               B, k, median_dbl(pv, k), median_dbl(rv, k), bi < 2 ? "," : "");
    }
    printf("  },\n");
    printf("  \"rho_rows\": [\n");
    for (int i = 0; i < nrows; i++) {
        RhoRow *r = &rows[i];
        printf("    {\"curve\": %d, \"B\": %d, \"t\": %d, \"n\": %u, \"Qx\": %u, \"Qy\": %u, \"adds\": %u, \"walks\": %u, \"qgen_adds\": %u, \"success\": %s}%s\n",
               r->curve, r->B, r->t, r->n, r->Qx, r->Qy, r->adds, r->walks, r->qgen_adds,
               r->success ? "true" : "false", i + 1 < nrows ? "," : "");
    }
    printf("  ],\n");
    printf("  \"no_sub_sqrt_claim\": true\n");
    printf("}\n");
    return 0;
}
