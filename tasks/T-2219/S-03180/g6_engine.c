#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>

static const uint64_t M1 = 0x9e3779b97f4a7c15ULL;
static const uint64_t M2 = 0xd1b54a32d192ed03ULL;
static const uint64_t M3 = 0x94d049bb133111ebULL;
static const uint64_t M4 = 0xbf58476d1ce4e5b9ULL;
static const uint64_t M5 = 0xdb4f0b9175ae2165ULL;
static const uint64_t M6 = 0xa0761d6478bd642fULL;
static const uint64_t CA_CONST = 0x63615f73656564ULL;
static const uint64_t CB_CONST = 0x63625f73656564ULL;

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

static inline uint64_t mulm_barrett(uint64_t a, uint64_t b, uint64_t r, uint64_t mu) {
    /* Exact for r < 2^48, a, b < r: prod < 2^96.
       mu = floor(2^96 / r) fits in 64 bits (since r > 2^40 => 2^96/r < 2^56).
       q = ((prod >> 40) * mu) >> 56; res = prod - q*r, then at most 2 subtracts of r. */
    __uint128_t prod = (__uint128_t)a * (__uint128_t)b;
    uint64_t q = (uint64_t)((((__uint128_t)(prod >> 40)) * (__uint128_t)mu) >> 56);
    uint64_t res = (uint64_t)(prod - (__uint128_t)q * (__uint128_t)r);
    if (res >= r) res -= r;
    if (res >= r) res -= r;
    return res;
}

static inline uint64_t canon_g6(uint64_t s, uint64_t r, uint64_t lam, uint64_t lam2, uint64_t mu) {
    uint64_t a = mulm_barrett(s, lam, r, mu);
    uint64_t b = mulm_barrett(s, lam2, r, mu);
    uint64_t m = 0;
    if (s != 0) {
        uint64_t rs = r - s;
        m = (s < rs) ? s : rs;
    }
    if (a != 0) {
        uint64_t ra = r - a;
        uint64_t v = (a < ra) ? a : ra;
        if (v < m) m = v;
    }
    if (b != 0) {
        uint64_t rb = r - b;
        uint64_t v = (b < rb) ? b : rb;
        if (v < m) m = v;
    }
    return m;
}

typedef struct {
    int id;
    int curve;
    int J;
    int table;
    uint64_t r;
    uint64_t lam;
    uint64_t salt_const;
    uint64_t steps;
    /* outputs */
    uint64_t lag2_200k, esc_200k;
    uint64_t lag2_4m, esc_4m;
    uint64_t lag2_8m, esc_8m;
    uint64_t lag2_16m, esc_16m;
    uint32_t detP;
    uint64_t detS;
} Job;

static void run_job(Job *jb) {
    uint64_t r = jb->r;
    uint64_t lam = jb->lam;
    uint64_t lam2 = mulm(lam, lam, r);
    uint64_t mu = (uint64_t)((((__uint128_t)1) << 96) / (__uint128_t)r);
    int J = jb->J;
    uint64_t base = 19562026ULL
        ^ (((uint64_t)jb->curve + 1ULL) * M1)
        ^ (((uint64_t)J) * M2)
        ^ (((uint64_t)jb->table + 1ULL) * M3);
    uint64_t ca = mix64(base ^ CA_CONST);
    uint64_t cb = mix64(rotl64(base, 23) ^ CB_CONST);

    uint64_t offs[1024];
    for (int jj = 0; jj < J; jj++) {
        uint64_t h1 = mix64(ca ^ (((uint64_t)jj + 1ULL) * M5));
        uint64_t h2 = mix64(cb ^ (((uint64_t)jj + 1ULL) * M6));
        uint64_t v = (h1 ^ h2) % r;
        if (v == 0) v = 1;
        offs[jj] = v;
    }

    uint64_t s0raw = mix64(ca ^ rotl64(cb, 17) ^ jb->salt_const);
    uint64_t s0 = 1ULL + (s0raw % (r - 1ULL));
    uint64_t state = canon_g6(s0, r, lam, lam2, mu);

    uint64_t hist[12];
    int hist_len = 0;
    int last_idx = 0;

    /* Ring buffer of size 128 (power of 2) for recent[0..64] */
    uint64_t recent[128];
    int rec_pos = 0;
    int rec_len = 0;
    uint32_t match_run[65];
    memset(match_run, 0, sizeof(match_run));
    uint32_t detP = 0;
    uint64_t detS = 0;

    uint64_t lag2_tot = 0, esc_tot = 0;
    jb->lag2_200k = jb->esc_200k = 0;
    jb->lag2_4m = jb->esc_4m = 0;
    jb->lag2_8m = jb->esc_8m = 0;

    int is_pow2 = ((J & (J - 1)) == 0);
    uint64_t jmask = (uint64_t)(J - 1);
    uint64_t steps = jb->steps;

    for (uint64_t step = 1; step <= steps; step++) {
        int found = 0;
        for (int l = 2; l <= hist_len; l++) {
            if (hist[l - 1] == state) {
                found = l;
                break;
            }
        }
        int idx;
        if (found != 0) {
            idx = is_pow2 ? ((last_idx + 1) & (int)jmask) : ((last_idx + 1) % J);
            esc_tot++;
            if (found == 2) lag2_tot++;
        } else {
            uint64_t h = mix64(state);
            idx = is_pow2 ? (int)(h & jmask) : (int)(h % (uint64_t)J);
        }

        uint64_t sum = state + offs[idx];
        if (sum >= r) sum -= r;
        uint64_t next = canon_g6(sum, r, lam, lam2, mu);

        if (found != 0) {
            hist_len = 1;
            hist[0] = state;
        } else {
            int nl = (hist_len < 12) ? (hist_len + 1) : 12;
            for (int k = nl - 1; k >= 1; k--) hist[k] = hist[k - 1];
            hist[0] = state;
            hist_len = nl;
        }
        last_idx = idx;
        state = next;

        if (step == 200000ULL) { jb->lag2_200k = lag2_tot; jb->esc_200k = esc_tot; }
        else if (step == 4000000ULL) { jb->lag2_4m = lag2_tot; jb->esc_4m = esc_tot; }
        else if (step == 8000000ULL) { jb->lag2_8m = lag2_tot; jb->esc_8m = esc_tot; }

        /* Passive sustained-3P period detector P=1..64 (only needed until detP != 0) */
        if (detP == 0) {
            rec_pos = (rec_pos - 1) & 127;
            recent[rec_pos] = state;
            if (rec_len < 65) rec_len++;
            int pmax = (rec_len - 1 < 64) ? (rec_len - 1) : 64;
            for (int p = 1; p <= pmax; p++) {
                if (state == recent[(rec_pos + p) & 127]) {
                    match_run[p]++;
                    if (match_run[p] >= (uint32_t)(3 * p)) {
                        detP = (uint32_t)p;
                        detS = step;
                        break;
                    }
                } else {
                    match_run[p] = 0;
                }
            }
        }
    }
    jb->lag2_16m = lag2_tot;
    jb->esc_16m = esc_tot;
    jb->detP = detP;
    jb->detS = detS;
}

typedef struct {
    Job *jobs;
    int n_jobs;
    int *next_idx;
    pthread_mutex_t *mtx;
} WorkerArg;

static void *worker_fn(void *arg) {
    WorkerArg *wa = (WorkerArg *)arg;
    while (1) {
        pthread_mutex_lock(wa->mtx);
        int i = *(wa->next_idx);
        if (i >= wa->n_jobs) {
            pthread_mutex_unlock(wa->mtx);
            break;
        }
        *(wa->next_idx) = i + 1;
        pthread_mutex_unlock(wa->mtx);
        run_job(&wa->jobs[i]);
    }
    return NULL;
}

int main(int argc, char **argv) {
    int n_threads = (argc >= 2) ? atoi(argv[1]) : 8;
    if (n_threads < 1) n_threads = 1;
    if (n_threads > 32) n_threads = 32;

    int cap = 4096, n = 0;
    Job *jobs = (Job *)malloc(sizeof(Job) * cap);
    int id, curve, J, table;
    unsigned long long r, lam, salt, steps;
    while (scanf("%d %d %d %d %llu %llu %llx %llu",
                 &id, &curve, &J, &table, &r, &lam, &salt, &steps) == 8) {
        if (n >= cap) {
            cap *= 2;
            jobs = (Job *)realloc(jobs, sizeof(Job) * cap);
        }
        jobs[n].id = id;
        jobs[n].curve = curve;
        jobs[n].J = J;
        jobs[n].table = table;
        jobs[n].r = (uint64_t)r;
        jobs[n].lam = (uint64_t)lam;
        jobs[n].salt_const = (uint64_t)salt;
        jobs[n].steps = (uint64_t)steps;
        n++;
    }

    int next_idx = 0;
    pthread_mutex_t mtx = PTHREAD_MUTEX_INITIALIZER;
    pthread_t th[32];
    WorkerArg wa = { jobs, n, &next_idx, &mtx };
    for (int t = 0; t < n_threads; t++) pthread_create(&th[t], NULL, worker_fn, &wa);
    for (int t = 0; t < n_threads; t++) pthread_join(th[t], NULL);

    for (int i = 0; i < n; i++) {
        Job *jb = &jobs[i];
        printf("%d %d %d %d %llx %llu %llu %llu %llu %llu %llu %llu %llu %u %llu\n",
               jb->id, jb->curve, jb->J, jb->table,
               (unsigned long long)jb->salt_const,
               (unsigned long long)jb->lag2_200k, (unsigned long long)jb->esc_200k,
               (unsigned long long)jb->lag2_4m, (unsigned long long)jb->esc_4m,
               (unsigned long long)jb->lag2_8m, (unsigned long long)jb->esc_8m,
               (unsigned long long)jb->lag2_16m, (unsigned long long)jb->esc_16m,
               jb->detP, (unsigned long long)jb->detS);
    }
    free(jobs);
    return 0;
}
