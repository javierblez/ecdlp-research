/* Ultra-fast fresh C11 multi-threaded scalar-class G6 walk engine for T-2263.
 * Hardware double quotient estimate (s, lam < 2^44 < 2^53), cyclotomic s*lam^2,
 * power-of-2 bitmask for J, atomic job queue; verified 708/708 on T-2037 checkpoints.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdatomic.h>
#include <pthread.h>

static const uint64_t K1 = 0x9e3779b97f4a7c15ULL;
static const uint64_t K2 = 0xd1b54a32d192ed03ULL;
static const uint64_t K3 = 0x94d049bb133111ebULL;
static const uint64_t K4 = 0xbf58476d1ce4e5b9ULL;
static const uint64_t K5 = 0xdb4f0b9175ae2165ULL;
static const uint64_t K6 = 0xa0761d6478bd642fULL;
static const uint64_t TAG_A = 0x63615f73656564ULL;
static const uint64_t TAG_B = 0x63625f73656564ULL;

static inline uint64_t sm64(uint64_t z) {
    z += K1;
    z = (z ^ (z >> 30)) * K4;
    z = (z ^ (z >> 27)) * K3;
    return z ^ (z >> 31);
}

static inline uint64_t rotl64(uint64_t x, int k) {
    return (x << k) | (x >> (64 - k));
}

static inline uint64_t fold_neg(uint64_t v, uint64_t r) {
    uint64_t nv = r - v;
    return (v <= nv) ? v : nv;
}

static inline uint64_t mul_mod_hw(uint64_t s, uint64_t lam, uint64_t r, double lam_over_r) {
    uint64_t q = (uint64_t)((double)s * lam_over_r);
    int64_t rem = (int64_t)(s * lam - q * r);
    if (rem < 0) rem += (int64_t)r;
    if ((uint64_t)rem >= r) rem -= (int64_t)r;
    return (uint64_t)rem;
}

static inline uint64_t fold_mu6_hw(uint64_t s, uint64_t r, uint64_t lam, int lam_sign, double lam_over_r) {
    if (__builtin_expect(s == 0, 0)) return 0;
    uint64_t a = mul_mod_hw(s, lam, r, lam_over_r);
    uint64_t b;
    if (lam_sign > 0) {
        b = a + s;
        if (b >= r) b -= r;
    } else {
        b = (a >= s) ? (a - s) : (a + r - s);
    }
    uint64_t x = fold_neg(s, r);
    uint64_t y = fold_neg(a, r);
    uint64_t z = fold_neg(b, r);
    uint64_t m = x < y ? x : y;
    return m < z ? m : z;
}

typedef struct {
    int id;
    uint32_t curve;
    uint32_t J;
    uint32_t table;
    uint64_t r;
    uint64_t lam;
    uint64_t salt;
    uint64_t l200k, e200k, l4m, e4m, l8m, e8m, l16m, e16m;
} Job;

static Job *g_jobs = NULL;
static int g_njobs = 0;
static uint64_t g_max_steps = 16000000ULL;
static _Atomic int g_next = 0;

static void run_one(Job *jb) {
    uint64_t r = jb->r;
    uint64_t lam = jb->lam;
    double lam_over_r = (double)lam / (double)r;
    uint64_t lam2 = (uint64_t)(((__uint128_t)lam * (__uint128_t)lam) % r);
    int lam_sign = 0;
    if ((lam2 + lam + 1ULL) % r == 0) lam_sign = +1;
    else if ((lam2 + r - lam + 1ULL) % r == 0) lam_sign = -1;
    else { fprintf(stderr, "Unexpected lam for r=%llu\n", (unsigned long long)r); exit(2); }

    uint32_t J = jb->J;
    uint32_t jmask = J - 1;

    uint64_t base = 19562026ULL
        ^ ((uint64_t)(jb->curve + 1) * K1)
        ^ ((uint64_t)J * K2)
        ^ ((uint64_t)(jb->table + 1) * K3);
    uint64_t ca = sm64(base ^ TAG_A);
    uint64_t cb = sm64(rotl64(base, 23) ^ TAG_B);

    uint64_t offs[1024];
    for (uint32_t t = 0; t < J; t++) {
        uint64_t hu = sm64(ca ^ ((uint64_t)(t + 1) * K5));
        uint64_t hv = sm64(cb ^ ((uint64_t)(t + 1) * K6));
        uint64_t v = (hu ^ hv) % r;
        if (v == 0) v = 1;
        offs[t] = v;
    }

    uint64_t raw0 = sm64(ca ^ rotl64(cb, 17) ^ jb->salt);
    uint64_t s0 = 1ULL + (raw0 % (r - 1ULL));
    uint64_t state = fold_mu6_hw(s0, r, lam, lam_sign, lam_over_r);

    uint64_t ring[16];
    int head = 0;
    int hlen = 0;
    uint32_t last_idx = 0;
    uint64_t lag2 = 0, esc = 0;

    uint64_t steps = g_max_steps;
    for (uint64_t step = 1; step <= steps; step++) {
        int hit = 0;
        for (int l = 2; l <= hlen; l++) {
            if (ring[(head - (l - 1)) & 15] == state) { hit = l; break; }
        }
        uint32_t idx;
        if (__builtin_expect(hit != 0, 0)) {
            idx = last_idx + 1;
            if (idx == J) idx = 0;
            esc++;
            if (hit == 2) lag2++;
            head = 0;
            ring[0] = state;
            hlen = 1;
        } else {
            idx = (uint32_t)(sm64(state) & jmask);
            head = (head + 1) & 15;
            ring[head] = state;
            if (hlen < 12) hlen++;
        }
        last_idx = idx;
        uint64_t nxt = state + offs[idx];
        if (nxt >= r) nxt -= r;
        state = fold_mu6_hw(nxt, r, lam, lam_sign, lam_over_r);

        if (__builtin_expect(step == 4000000ULL || step == 8000000ULL || step == 16000000ULL || step == 200000ULL, 0)) {
            if (step == 200000ULL) { jb->l200k = lag2; jb->e200k = esc; }
            else if (step == 4000000ULL) { jb->l4m = lag2; jb->e4m = esc; }
            else if (step == 8000000ULL) { jb->l8m = lag2; jb->e8m = esc; }
            else if (step == 16000000ULL) { jb->l16m = lag2; jb->e16m = esc; }
        }
    }
}

static void *worker(void *arg) {
    (void)arg;
    for (;;) {
        int idx = atomic_fetch_add(&g_next, 1);
        if (idx >= g_njobs) break;
        run_one(&g_jobs[idx]);
    }
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "Usage: %s <jobs.tsv> <out.tsv> <nthreads> [max_steps]\n", argv[0]);
        return 1;
    }
    int nthreads = atoi(argv[3]);
    if (argc >= 5) g_max_steps = strtoull(argv[4], NULL, 10);

    FILE *fi = fopen(argv[1], "r");
    if (!fi) { perror("open in"); return 1; }
    int cap = 16384;
    g_jobs = malloc((size_t)cap * sizeof(Job));
    char line[512];
    while (fgets(line, sizeof(line), fi)) {
        if (line[0] == '#' || line[0] == '\n') continue;
        if (g_njobs == cap) {
            cap *= 2;
            g_jobs = realloc(g_jobs, (size_t)cap * sizeof(Job));
        }
        Job *jb = &g_jobs[g_njobs];
        memset(jb, 0, sizeof(Job));
        if (sscanf(line, "%d %u %u %u %llu %llu %llx",
                   &jb->id, &jb->curve, &jb->J, &jb->table,
                   (unsigned long long *)&jb->r, (unsigned long long *)&jb->lam,
                   (unsigned long long *)&jb->salt) == 7) {
            g_njobs++;
        }
    }
    fclose(fi);

    pthread_t *ths = malloc((size_t)nthreads * sizeof(pthread_t));
    for (int t = 0; t < nthreads; t++) pthread_create(&ths[t], NULL, worker, NULL);
    for (int t = 0; t < nthreads; t++) pthread_join(ths[t], NULL);
    free(ths);

    FILE *fo = fopen(argv[2], "w");
    if (!fo) { perror("open out"); return 1; }
    for (int i = 0; i < g_njobs; i++) {
        Job *jb = &g_jobs[i];
        fprintf(fo, "%d %llu %llu %llu %llu %llu %llu %llu %llu\n",
                jb->id,
                (unsigned long long)jb->l200k, (unsigned long long)jb->e200k,
                (unsigned long long)jb->l4m, (unsigned long long)jb->e4m,
                (unsigned long long)jb->l8m, (unsigned long long)jb->e8m,
                (unsigned long long)jb->l16m, (unsigned long long)jb->e16m);
    }
    fclose(fo);
    free(g_jobs);
    return 0;
}
