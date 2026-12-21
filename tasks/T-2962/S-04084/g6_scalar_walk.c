/*
 * Independent scalar-class G6 walk for T-2962.
 * Model: mu6 orbit canonicalized to the minimum numeric representative;
 * SplitMix64 hash of the canonical scalar for the natural jump index;
 * index+1 escape on a lag-2..12 repeat, with history reset to the escape source.
 * Table offsets come from the published (ca, cb) seed recipe.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>

typedef unsigned __int128 u128;

static const uint64_t MIX_A = 0x9e3779b97f4a7c15ULL;
static const uint64_t MIX_B = 0xbf58476d1ce4e5b9ULL;
static const uint64_t MIX_C = 0x94d049bb133111ebULL;
static const uint64_t SEED_J = 0xd1b54a32d192ed03ULL;
static const uint64_t SEED_T = 0x94d049bb133111ebULL;
static const uint64_t OFF_A = 0xdb4f0b9175ae2165ULL;
static const uint64_t OFF_B = 0xa0761d6478bd642fULL;
static const uint64_t CA_TAG = 0x63615f73656564ULL;
static const uint64_t CB_TAG = 0x63625f73656564ULL;
static const uint64_t BASE_SEED = 19562026ULL;

static inline uint64_t mix64(uint64_t z) {
    z += MIX_A;
    z = (z ^ (z >> 30)) * MIX_B;
    z = (z ^ (z >> 27)) * MIX_C;
    return z ^ (z >> 31);
}

static inline uint64_t rotl64(uint64_t x, int k) {
    return (x << k) | (x >> (64 - k));
}

static inline uint64_t mulmod(uint64_t a, uint64_t b, uint64_t r) {
    return (uint64_t)(((u128)a * (u128)b) % (u128)r);
}

static inline uint64_t canon_mu6(uint64_t s, uint64_t r, uint64_t lam, uint64_t lam2) {
    uint64_t a = mulmod(s, lam, r);
    uint64_t b = mulmod(s, lam2, r);
    uint64_t m = (s == 0) ? 0 : (s < r - s ? s : r - s);
    if (a != 0) {
        uint64_t v = a < r - a ? a : r - a;
        if (v < m) m = v;
    }
    if (b != 0) {
        uint64_t v = b < r - b ? b : r - b;
        if (v < m) m = v;
    }
    return m;
}

typedef struct {
    int id;
    int curve;
    int J;
    int table;
    int salt_idx;
    uint64_t r;
    uint64_t lam;
    uint64_t start_const;
    uint64_t steps;
    uint64_t lag2_200k, esc_200k;
    uint64_t lag2_4m, esc_4m;
    uint64_t lag2_8m, esc_8m;
    uint64_t lag2_16m, esc_16m;
    uint32_t detp;
    uint64_t det_step;
} Job;

static Job *jobs;
static int njobs;
static int next_job;
static pthread_mutex_t mtx = PTHREAD_MUTEX_INITIALIZER;

static void run_job(Job *jb) {
    uint64_t r = jb->r;
    uint64_t lam = jb->lam;
    uint64_t lam2 = mulmod(lam, lam, r);
    uint64_t J = (uint64_t)jb->J;
    int pow2 = (J & (J - 1ULL)) == 0;
    uint64_t mask = J - 1ULL;

    uint64_t base = BASE_SEED
        ^ (((uint64_t)jb->curve + 1ULL) * MIX_A)
        ^ (J * SEED_J)
        ^ (((uint64_t)jb->table + 1ULL) * SEED_T);
    uint64_t ca = mix64(base ^ CA_TAG);
    uint64_t cb = mix64(rotl64(base, 23) ^ CB_TAG);

    uint64_t offs[256];
    for (uint64_t j = 0; j < J; j++) {
        uint64_t h1 = mix64(ca ^ ((j + 1ULL) * OFF_A));
        uint64_t h2 = mix64(cb ^ ((j + 1ULL) * OFF_B));
        uint64_t v = (h1 ^ h2) % r;
        offs[j] = v ? v : 1ULL;
    }

    uint64_t s0raw = mix64(ca ^ rotl64(cb, 17) ^ jb->start_const);
    uint64_t raw = 1ULL + (s0raw % (r - 1ULL));
    uint64_t state = canon_mu6(raw, r, lam, lam2);

    uint64_t hist[16];
    memset(hist, 0, sizeof(hist));
    int hp = 0;
    int hist_len = 0;
    uint64_t last_idx = 0;

    uint64_t rec[256];
    memset(rec, 0, sizeof(rec));
    int rp = 0;
    int rec_len = 0;
    uint32_t match_run[129];
    memset(match_run, 0, sizeof(match_run));

    uint64_t lag2 = 0, esc = 0;
    uint64_t l200 = 0, e200 = 0, l4 = 0, e4 = 0, l8 = 0, e8 = 0;
    uint32_t detp = 0;
    uint64_t det_step = 0;
    uint64_t steps = jb->steps;

    for (uint64_t step = 1; step <= steps; step++) {
        int lim = hist_len < 12 ? hist_len : 12;
        int found = 0;
        for (int lag = 2; lag <= lim; lag++) {
            if (hist[(hp - lag) & 15] == state) {
                found = lag;
                break;
            }
        }
        uint64_t idx;
        if (found) {
            uint64_t ni = last_idx + 1ULL;
            idx = (ni == J) ? 0ULL : ni;
            esc++;
            if (found == 2) lag2++;
        } else {
            uint64_t h = mix64(state);
            idx = pow2 ? (h & mask) : (h % J);
        }

        uint64_t sum = state + offs[idx];
        if (sum >= r) sum -= r;
        uint64_t next = canon_mu6(sum, r, lam, lam2);

        if (found) {
            hist_len = 1;
            hp = 1;
            hist[0] = state;
        } else {
            hist[hp & 15] = state;
            hp++;
            if (hist_len < 12) hist_len++;
        }
        last_idx = idx;
        state = next;

        if (step == 200000ULL) { l200 = lag2; e200 = esc; }
        else if (step == 4000000ULL) { l4 = lag2; e4 = esc; }
        else if (step == 8000000ULL) { l8 = lag2; e8 = esc; }

        rec[rp & 255] = state;
        if (rec_len < 129) rec_len++;
        if (detp == 0) {
            int pmax = rec_len - 1;
            if (pmax > 128) pmax = 128;
            for (int p = 1; p <= pmax; p++) {
                if (state == rec[(rp - p) & 255]) {
                    uint32_t mr = ++match_run[p];
                    if (mr >= (uint32_t)(3 * p)) {
                        detp = (uint32_t)p;
                        det_step = step;
                        break;
                    }
                } else {
                    match_run[p] = 0;
                }
            }
        }
        rp++;
    }

    jb->lag2_200k = l200; jb->esc_200k = e200;
    jb->lag2_4m = l4; jb->esc_4m = e4;
    jb->lag2_8m = l8; jb->esc_8m = e8;
    jb->lag2_16m = lag2; jb->esc_16m = esc;
    jb->detp = detp; jb->det_step = det_step;
}

static void *worker(void *arg) {
    (void)arg;
    for (;;) {
        int i;
        pthread_mutex_lock(&mtx);
        i = next_job++;
        pthread_mutex_unlock(&mtx);
        if (i >= njobs) break;
        run_job(&jobs[i]);
    }
    return NULL;
}

int main(int argc, char **argv) {
    int nthreads = argc >= 2 ? atoi(argv[1]) : 4;
    if (nthreads < 1) nthreads = 1;
    int cap = 4096;
    jobs = (Job *)malloc((size_t)cap * sizeof(Job));
    njobs = 0;
    char line[512];
    while (fgets(line, sizeof(line), stdin)) {
        if (line[0] == '\n' || line[0] == '#') continue;
        if (njobs == cap) {
            cap *= 2;
            jobs = (Job *)realloc(jobs, (size_t)cap * sizeof(Job));
        }
        Job *jb = &jobs[njobs++];
        memset(jb, 0, sizeof(*jb));
        unsigned long long steps = 16000000ULL;
        int parsed = sscanf(line, "%d %d %d %d %d %llu %llu %llx %llu",
                            &jb->id, &jb->curve, &jb->J, &jb->table, &jb->salt_idx,
                            (unsigned long long *)&jb->r,
                            (unsigned long long *)&jb->lam,
                            (unsigned long long *)&jb->start_const,
                            &steps);
        if (parsed < 8) {
            fprintf(stderr, "bad line: %s\n", line);
            return 1;
        }
        jb->steps = (parsed >= 9) ? (uint64_t)steps : 16000000ULL;
        if (jb->J < 2 || jb->J > 256) {
            fprintf(stderr, "bad J\n");
            return 1;
        }
    }
    next_job = 0;
    pthread_t *th = (pthread_t *)malloc((size_t)nthreads * sizeof(pthread_t));
    for (int t = 0; t < nthreads; t++) pthread_create(&th[t], NULL, worker, NULL);
    for (int t = 0; t < nthreads; t++) pthread_join(th[t], NULL);
    free(th);
    for (int i = 0; i < njobs; i++) {
        Job *jb = &jobs[i];
        printf("%d %d %d %d %d %llu %llu %llu %llu %llu %llu %llu %llu %u %llu\n",
               jb->id, jb->curve, jb->J, jb->table, jb->salt_idx,
               (unsigned long long)jb->lag2_200k, (unsigned long long)jb->esc_200k,
               (unsigned long long)jb->lag2_4m, (unsigned long long)jb->esc_4m,
               (unsigned long long)jb->lag2_8m, (unsigned long long)jb->esc_8m,
               (unsigned long long)jb->lag2_16m, (unsigned long long)jb->esc_16m,
               jb->detp, (unsigned long long)jb->det_step);
    }
    free(jobs);
    return 0;
}
