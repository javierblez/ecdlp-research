/*
 * T-2265 Fresh Multi-Threaded C Scalar-Class G6 Engine
 * Implements the declared scalar-class G6 walk:
 *   - mu6 orbit canonicalisation in Z_r (minimum of {s, r-s, lam*s, r-lam*s, lam^2*s, r-lam^2*s})
 *   - SplitMix64 mix64(canonical) mod J natural index
 *   - Lag-2..12 repeat escape via (last_idx + 1) & (J - 1) with history reset to source state
 *   - Passive sustained-3P exact period detector P=1..64 (128-slot ring buffer, zero-shift)
 */
#include <stdint.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>
#include <time.h>

#define M1 0x9e3779b97f4a7c15ULL
#define M2 0xd1b54a32d192ed03ULL
#define M3 0x94d049bb133111ebULL
#define M4 0xbf58476d1ce4e5b9ULL
#define M5 0xdb4f0b9175ae2165ULL
#define M6 0xa0761d6478bd642fULL
#define CA_CONST 0x63615f73656564ULL
#define CB_CONST 0x63625f73656564ULL
#define STEPS 16000000ULL

static inline uint64_t mix64(uint64_t z) {
    z += M1;
    z = (z ^ (z >> 30)) * M4;
    z = (z ^ (z >> 27)) * M3;
    return z ^ (z >> 31);
}

static inline uint64_t rotl64(uint64_t x, int k) {
    return (x << k) | (x >> (64 - k));
}

static inline uint64_t mulm(uint64_t a, uint64_t b, uint64_t r) {
    return (uint64_t)(((__uint128_t)a * (__uint128_t)b) % (__uint128_t)r);
}

static inline uint64_t canon(uint64_t s, uint64_t r, uint64_t lam, uint64_t lam2) {
    uint64_t a = mulm(s, lam, r);
    uint64_t b = mulm(s, lam2, r);
    uint64_t m = 0;
    if (s != 0) { uint64_t rs = r - s; m = s < rs ? s : rs; }
    if (a != 0) { uint64_t ra = r - a; uint64_t v = a < ra ? a : ra; if (v < m) m = v; }
    if (b != 0) { uint64_t rb = r - b; uint64_t v = b < rb ? b : rb; if (v < m) m = v; }
    return m;
}

typedef struct {
    int id;
    uint32_t curve, J, table;
    uint64_t r, lam, salt_const;
} Job;

typedef struct {
    uint64_t lag2_200k, esc_200k, lag2_4m, esc_4m, lag2_16m, esc_16m;
    uint32_t detp_any;
} Res;

static Res run_one(const Job *jb) {
    const uint64_t r = jb->r;
    const uint64_t lam = jb->lam;
    const uint64_t lam2 = mulm(lam, lam, r);
    const uint32_t J = jb->J;
    const uint64_t jmask = (uint64_t)J - 1ULL;

    uint64_t base = 19562026ULL
        ^ (((uint64_t)jb->curve + 1ULL) * M1)
        ^ (((uint64_t)jb->J) * M2)
        ^ (((uint64_t)jb->table + 1ULL) * M3);
    uint64_t ca = mix64(base ^ CA_CONST);
    uint64_t cb = mix64(rotl64(base, 23) ^ CB_CONST);

    uint64_t offs[1024];
    for (uint32_t jj = 0; jj < J; jj++) {
        uint64_t h1 = mix64(ca ^ (((uint64_t)jj + 1ULL) * M5));
        uint64_t h2 = mix64(cb ^ (((uint64_t)jj + 1ULL) * M6));
        uint64_t v = (h1 ^ h2) % r;
        if (v == 0) v = 1;
        offs[jj] = v;
    }

    uint64_t s0raw = mix64(ca ^ rotl64(cb, 17) ^ jb->salt_const);
    uint64_t s = 1ULL + (s0raw % (r - 1ULL));
    uint64_t state = canon(s, r, lam, lam2);

    uint64_t hist[12];
    int hist_len = 0;
    uint32_t last_idx = 0;

    uint64_t ring[128];
    uint32_t rpos = 0;
    uint32_t match_run[65];
    memset(match_run, 0, sizeof(match_run));
    uint32_t detp_any = 0;

    uint64_t lag2_tot = 0, esc_tot = 0;
    uint64_t lag2_200k = 0, esc_200k = 0, lag2_4m = 0, esc_4m = 0;

    for (uint64_t step = 1; step <= STEPS; step++) {
        int lim = hist_len < 12 ? hist_len : 12;
        int found = 0;
        for (int l = 2; l <= lim; l++) {
            if (hist[l - 1] == state) { found = l; break; }
        }
        uint32_t idx;
        if (found != 0) {
            idx = (last_idx + 1U) & (uint32_t)jmask;
            esc_tot++;
            if (found == 2) lag2_tot++;
        } else {
            idx = (uint32_t)(mix64(state) & jmask);
        }
        uint64_t sum = state + offs[idx];
        if (sum >= r) sum -= r;
        uint64_t next = canon(sum, r, lam, lam2);

        if (found != 0) {
            hist_len = 1;
            hist[0] = state;
        } else {
            int nl = hist_len < 12 ? hist_len + 1 : 12;
            for (int k = nl - 1; k >= 1; k--) hist[k] = hist[k - 1];
            hist[0] = state;
            hist_len = nl;
        }
        last_idx = idx;
        state = next;

        if (__builtin_expect(step == 200000ULL, 0)) { lag2_200k = lag2_tot; esc_200k = esc_tot; }
        else if (__builtin_expect(step == 4000000ULL, 0)) { lag2_4m = lag2_tot; esc_4m = esc_tot; }

        if (detp_any == 0) {
            rpos++;
            ring[rpos & 127U] = state;
            uint32_t maxp = rpos <= 64U ? (rpos - 1U) : 64U;
            for (uint32_t p = 1; p <= maxp; p++) {
                if (state == ring[(rpos - p) & 127U]) {
                    uint32_t mr = ++match_run[p];
                    if (__builtin_expect(mr >= 3U * p, 0)) {
                        detp_any = p;
                        break;
                    }
                } else {
                    match_run[p] = 0;
                }
            }
        }
    }

    return (Res){lag2_200k, esc_200k, lag2_4m, esc_4m, lag2_tot, esc_tot, detp_any};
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
        int i = g_next++;
        pthread_mutex_unlock(&g_mtx);
        if (i >= g_njobs) break;
        g_res[i] = run_one(&g_jobs[i]);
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
    int cap = 4096;
    g_jobs = (Job *)malloc((size_t)cap * sizeof(Job));
    char line[256];
    while (fgets(line, sizeof(line), fi)) {
        if (line[0] == '#' || line[0] == '\n') continue;
        if (g_njobs >= cap) { cap *= 2; g_jobs = (Job *)realloc(g_jobs, (size_t)cap * sizeof(Job)); }
        Job jb;
        unsigned long long r_u, l_u, s_u;
        if (sscanf(line, "%d\t%u\t%u\t%u\t%llu\t%llu\t%llx",
                   &jb.id, &jb.curve, &jb.J, &jb.table, &r_u, &l_u, &s_u) == 7) {
            jb.r = (uint64_t)r_u; jb.lam = (uint64_t)l_u; jb.salt_const = (uint64_t)s_u;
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
    fprintf(stderr, "Completed %d runs (%.3f B steps) in %.2f s on %d threads (%.1f M steps/s)\n",
            g_njobs, g_njobs * 0.016, dt, nthreads, g_njobs * 16.0 / dt);

    FILE *fo = fopen(argv[3], "w");
    if (!fo) { perror("fopen out"); return 1; }
    for (int i = 0; i < g_njobs; i++) {
        Res *rs = &g_res[i];
        fprintf(fo, "%d\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%u\n",
                g_jobs[i].id,
                (unsigned long long)rs->lag2_200k, (unsigned long long)rs->esc_200k,
                (unsigned long long)rs->lag2_4m, (unsigned long long)rs->esc_4m,
                (unsigned long long)rs->lag2_16m, (unsigned long long)rs->esc_16m,
                rs->detp_any);
    }
    fclose(fo);
    free(g_jobs); free(g_res);
    return 0;
}
