/*
 * T-2370 Fresh Multi-Threaded C Scalar-Class Engine
 * Tests 5 seed-paired modes at W=16, J in {16, 32, 64}, DB in {4, 10}:
 *   mode 0 (plain): no negation canonicalisation; escape (base + 1) & jmask
 *   mode 1 (m1):    negation canonicalisation; escape (base + 1) & jmask
 *   mode 2 (m4):    negation canonicalisation; escape hash(rep) NO exclusion
 *   mode 3 (m5):    negation canonicalisation; escape hash(rep, walker_id) (with exclusion: != base)
 *   mode 4 (m6):    negation canonicalisation; escape hash(rep) WITH exclusion (if == base -> base + 1)
 */
#include <stdint.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
#include <time.h>

#define W_FIXED 16
#define J_MAX 64
#define SENTINEL UINT64_MAX

static inline uint64_t sm64(uint64_t x) {
    x += 0x9E3779B97F4A7C15ULL;
    x = (x ^ (x >> 30)) * 0xBF58476D1CE4E5B9ULL;
    x = (x ^ (x >> 27)) * 0x94D049BB133111EBULL;
    return x ^ (x >> 31);
}

static uint64_t inv_mod(uint64_t a, uint64_t m) {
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

typedef struct { uint64_t key, a, b; } DpSlot;
typedef struct { DpSlot *slots; size_t cap, len; } DpTable;

static void dp_init(DpTable *t, size_t cap) {
    t->cap = cap; t->len = 0;
    t->slots = (DpSlot *)malloc(cap * sizeof(DpSlot));
    for (size_t i = 0; i < cap; i++) t->slots[i].key = SENTINEL;
}
static void dp_free(DpTable *t) { free(t->slots); t->slots = NULL; }
static void dp_grow(DpTable *t) {
    size_t ncap = t->cap * 2;
    DpSlot *ns = (DpSlot *)malloc(ncap * sizeof(DpSlot));
    for (size_t i = 0; i < ncap; i++) ns[i].key = SENTINEL;
    size_t mask = ncap - 1;
    for (size_t i = 0; i < t->cap; i++) {
        if (t->slots[i].key != SENTINEL) {
            size_t idx = (size_t)((t->slots[i].key * 0x9E3779B97F4A7C15ULL) >> 32) & mask;
            while (ns[idx].key != SENTINEL) idx = (idx + 1) & mask;
            ns[idx] = t->slots[i];
        }
    }
    free(t->slots); t->slots = ns; t->cap = ncap;
}
static inline bool dp_get_or_insert(DpTable *t, uint64_t key, uint64_t a, uint64_t b, uint64_t *a2, uint64_t *b2) {
    if (t->len * 2 >= t->cap) dp_grow(t);
    size_t mask = t->cap - 1;
    size_t idx = (size_t)((key * 0x9E3779B97F4A7C15ULL) >> 32) & mask;
    for (;;) {
        uint64_t cur = t->slots[idx].key;
        if (cur == key) { *a2 = t->slots[idx].a; *b2 = t->slots[idx].b; return true; }
        if (cur == SENTINEL) {
            t->slots[idx].key = key; t->slots[idx].a = a; t->slots[idx].b = b; t->len++;
            return false;
        }
        idx = (idx + 1) & mask;
    }
}

typedef struct {
    int cell_idx, p_idx, inst_idx, J, DB, mode;
    uint64_t r, n, seed;
    int cap_mult;
} Job;

typedef struct {
    uint32_t steps, dps, useless, lag2, lag3, lag4, capped;
    uint8_t trapped, found, k_ok;
} Res;

static Res run_one(const Job *jb) {
    const uint64_t r = jb->r, n = jb->n, seed = jb->seed;
    const int J = jb->J, db = jb->DB, mode = jb->mode;

    int logJ = 0;
    while ((1 << logJ) < J) logJ++;
    const uint32_t jmask = (uint32_t)(J - 1);
    const int shift = 64 - logJ;

    uint64_t JA[J_MAX], JB[J_MAX], JD[J_MAX];
    for (int j = 0; j < J; j++) {
        uint64_t s = sm64(seed ^ (0x4A554D50ULL + (uint64_t)j * 0x100000001B3ULL));
        uint64_t ja = 1 + (sm64(s) % (r - 2));
        uint64_t jb_v = 1 + (sm64(s ^ 0xABCDEFULL) % (r - 2));
        JA[j] = ja; JB[j] = jb_v;
        JD[j] = (ja + ((__uint128_t)jb_v * n) % r) % r;
    }

    uint64_t ws_s[W_FIXED], ws_a[W_FIXED], ws_b[W_FIXED], ws_rng[W_FIXED];
    uint64_t ws_h[W_FIXED][4];
    uint32_t ws_steps[W_FIXED];
    for (int i = 0; i < W_FIXED; i++) {
        uint64_t rng = sm64(seed ^ (0x57414C4BULL + (uint64_t)i * 0x9E3779B97F4A7C15ULL));
        rng += 0x9E3779B97F4A7C15ULL; uint64_t a = 1 + (sm64(rng) % (r - 2));
        rng += 0x9E3779B97F4A7C15ULL; uint64_t b = 1 + (sm64(rng) % (r - 2));
        ws_s[i] = (a + ((__uint128_t)b * n) % r) % r;
        ws_a[i] = a; ws_b[i] = b; ws_rng[i] = rng;
        ws_h[i][0] = ws_h[i][1] = ws_h[i][2] = ws_h[i][3] = SENTINEL;
        ws_steps[i] = 0;
    }

    DpTable dp;
    dp_init(&dp, db <= 4 ? 4096 : 256);

    const uint64_t dpmask = (1ULL << db) - 1ULL;
    const double sqrtr = sqrt((double)r);
    const uint32_t wcap = (uint32_t)sqrtr;
    const uint32_t gcap = (uint32_t)((double)jb->cap_mult * sqrtr);

    uint32_t steps = 0, dps = 0, useless = 0, lag2 = 0, lag3 = 0, lag4 = 0, capped = 0;
    uint8_t found = 0, k_ok = 0;

    while (!found && steps < gcap) {
        for (int i = 0; i < W_FIXED; i++) {
            if (found) break;
            uint64_t s = ws_s[i], a = ws_a[i], b = ws_b[i];
            if (mode != 0 && s > r - s) {
                s = r - s;
                a = (a == 0) ? 0 : (r - a);
                b = (b == 0) ? 0 : (r - b);
            }
            uint64_t rep = s;
            bool cyc = false;
            if (ws_h[i][1] == rep) { lag2++; cyc = true; }
            else if (ws_h[i][2] == rep) { lag3++; cyc = true; }
            else if (ws_h[i][3] == rep) { lag4++; cyc = true; }

            if ((rep & dpmask) == 0ULL) {
                dps++;
                uint64_t a2 = 0, b2 = 0;
                if (dp_get_or_insert(&dp, rep, a, b, &a2, &b2)) {
                    if ((a2 == a && b2 == b) || b == b2) {
                        useless++;
                    } else {
                        uint64_t num = (a2 >= a) ? (a2 - a) : (a2 + r - a);
                        uint64_t den = (b >= b2) ? (b - b2) : (b + r - b2);
                        uint64_t k_rec = (uint64_t)(((__uint128_t)num * (__uint128_t)inv_mod(den, r)) % (__uint128_t)r);
                        found = 1;
                        k_ok = (k_rec == n) ? 1 : 0;
                        break;
                    }
                }
            }

            uint32_t base = (uint32_t)(sm64(rep ^ 0x9E3779B97F4A7C15ULL) >> shift);
            uint32_t idx = base;
            if (cyc) {
                if (mode == 0 || mode == 1) {
                    idx = (base + 1U) & jmask;
                } else if (mode == 2) {
                    /* m4: hash(rep) with NO exclusion */
                    idx = (uint32_t)(sm64(rep ^ 0xD1B54A32D192ED03ULL) >> shift);
                } else if (mode == 3) {
                    /* m5: hash(rep, walker_id) (deterministic per walker, breaks cross-walker merge) */
                    idx = (uint32_t)(sm64(rep ^ (((uint64_t)(i + 1) * 0xBF58476D1CE4E5B9ULL) ^ 0xD1B54A32D192ED03ULL)) >> shift);
                } else {
                    /* m6: hash(rep) WITH exclusion (if == base -> base + 1) */
                    uint32_t h = (uint32_t)(sm64(rep ^ 0xD1B54A32D192ED03ULL) >> shift);
                    idx = (h == base) ? ((base + 1U) & jmask) : h;
                }
            }

            uint64_t ns = s + JD[idx]; if (ns >= r) ns -= r;
            uint64_t na = a + JA[idx]; if (na >= r) na -= r;
            uint64_t nb = b + JB[idx]; if (nb >= r) nb -= r;
            ws_s[i] = ns; ws_a[i] = na; ws_b[i] = nb;
            ws_h[i][3] = ws_h[i][2]; ws_h[i][2] = ws_h[i][1]; ws_h[i][1] = ws_h[i][0]; ws_h[i][0] = rep;
            ws_steps[i]++;
            steps++;

            if (__builtin_expect(ws_steps[i] >= wcap, 0)) {
                capped++;
                uint64_t rng = ws_rng[i];
                rng += 0x9E3779B97F4A7C15ULL; uint64_t a2 = 1 + (sm64(rng) % (r - 2));
                rng += 0x9E3779B97F4A7C15ULL; uint64_t b2 = 1 + (sm64(rng) % (r - 2));
                ws_s[i] = (a2 + ((__uint128_t)b2 * n) % r) % r;
                ws_a[i] = a2; ws_b[i] = b2; ws_rng[i] = rng;
                ws_h[i][0] = ws_h[i][1] = ws_h[i][2] = ws_h[i][3] = SENTINEL;
                ws_steps[i] = 0;
            }
        }
    }

    dp_free(&dp);
    return (Res){steps, dps, useless, lag2, lag3, lag4, capped, (uint8_t)(1 - found), found, k_ok};
}

static Job *g_jobs = NULL;
static Res *g_res = NULL;
static int g_njobs = 0;
static int g_next = 0;
static pthread_mutex_t g_mtx = PTHREAD_MUTEX_INITIALIZER;

static void *worker(void *arg) {
    (void)arg;
    for (;;) {
        pthread_mutex_lock(&g_mtx);
        int start = g_next;
        int end = start + 64;
        if (end > g_njobs) end = g_njobs;
        g_next = end;
        pthread_mutex_unlock(&g_mtx);
        if (start >= g_njobs) break;
        for (int i = start; i < end; i++) g_res[i] = run_one(&g_jobs[i]);
    }
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "Usage: %s <jobs.tsv> <threads> <out.tsv>\n", argv[0]);
        return 2;
    }
    FILE *fi = fopen(argv[1], "r");
    if (!fi) { perror("fopen jobs"); return 1; }
    int cap = 60000;
    g_jobs = (Job *)malloc((size_t)cap * sizeof(Job));
    char line[256];
    while (fgets(line, sizeof(line), fi)) {
        if (line[0] == '#' || line[0] == '\n') continue;
        if (g_njobs >= cap) { cap *= 2; g_jobs = (Job *)realloc(g_jobs, (size_t)cap * sizeof(Job)); }
        Job jb;
        unsigned long long r_u, n_u, s_u;
        if (sscanf(line, "%d\t%d\t%d\t%d\t%d\t%d\t%llu\t%llu\t%llu\t%d",
                   &jb.cell_idx, &jb.p_idx, &jb.inst_idx, &jb.J, &jb.DB, &jb.mode,
                   &r_u, &n_u, &s_u, &jb.cap_mult) == 10) {
            jb.r = (uint64_t)r_u; jb.n = (uint64_t)n_u; jb.seed = (uint64_t)s_u;
            g_jobs[g_njobs++] = jb;
        }
    }
    fclose(fi);

    g_res = (Res *)calloc((size_t)g_njobs, sizeof(Res));
    int nthreads = atoi(argv[2]);
    if (nthreads < 1) nthreads = 1;

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    pthread_t *ths = (pthread_t *)malloc((size_t)nthreads * sizeof(pthread_t));
    for (int i = 0; i < nthreads; i++) pthread_create(&ths[i], NULL, worker, NULL);
    for (int i = 0; i < nthreads; i++) pthread_join(ths[i], NULL);
    free(ths);
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dt = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);

    uint64_t tot_steps = 0, tot_found = 0, tot_kok = 0, tot_trapped = 0;
    for (int i = 0; i < g_njobs; i++) {
        tot_steps += g_res[i].steps; tot_found += g_res[i].found;
        tot_kok += g_res[i].k_ok; tot_trapped += g_res[i].trapped;
    }
    fprintf(stderr, "Completed %d jobs in %.3f s on %d threads: %.3f B steps (%.1f M steps/s) | found=%llu k_ok=%llu trapped=%llu\n",
            g_njobs, dt, nthreads, tot_steps / 1e9, tot_steps / dt / 1e6,
            (unsigned long long)tot_found, (unsigned long long)tot_kok, (unsigned long long)tot_trapped);

    FILE *fo = fopen(argv[3], "w");
    if (!fo) { perror("fopen out"); return 1; }
    for (int i = 0; i < g_njobs; i++) {
        Job *jb = &g_jobs[i]; Res *rs = &g_res[i];
        fprintf(fo, "%d\t%d\t%d\t%d\t%d\t%d\t%u\t%u\t%u\t%u\t%u\t%u\t%u\t%u\t%u\t%u\n",
                jb->cell_idx, jb->p_idx, jb->inst_idx, jb->J, jb->DB, jb->mode,
                rs->steps, rs->dps, rs->useless, rs->lag2, rs->lag3, rs->lag4, rs->capped,
                rs->trapped, rs->found, rs->k_ok);
    }
    fclose(fo);
    free(g_jobs); free(g_res);
    return 0;
}
