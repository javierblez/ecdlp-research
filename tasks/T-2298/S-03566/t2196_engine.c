/*
 * Clean-room C engine for T-2196: Activity-gated trap detector (scalar-class G6 walk).
 * Uses Montgomery multiplication (zero divq in inner loop) and ring buffers.
 * Compiles with: gcc -O3 -march=native -pthread t2196_engine.c -o t2196_engine
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>

typedef unsigned __int128 u128;

static const uint64_t M1 = 0x9e3779b97f4a7c15ULL;
static const uint64_t M2 = 0xd1b54a32d192ed03ULL;
static const uint64_t M3 = 0x94d049bb133111ebULL;
static const uint64_t M4 = 0xbf58476d1ce4e5b9ULL;
static const uint64_t M5 = 0xdb4f0b9175ae2165ULL;
static const uint64_t M6 = 0xa0761d6478bd642fULL;
static const uint64_t CA_CONST = 0x63615f73656564ULL;
static const uint64_t CB_CONST = 0x63625f73656564ULL;
static const uint64_t STEPS = 16000000ULL;

static inline uint64_t mix64(uint64_t z) {
    z += M1;
    z = (z ^ (z >> 30)) * M4;
    z = (z ^ (z >> 27)) * M3;
    return z ^ (z >> 31);
}

static inline uint64_t rotl64(uint64_t x, int k) {
    return (x << k) | (x >> (64 - k));
}

static uint64_t inv_mod_2_64(uint64_t r) {
    uint64_t inv = 1;
    for (int i = 0; i < 6; i++) inv *= 2 - r * inv;
    return inv;
}

static inline uint64_t mont_mul(uint64_t a, uint64_t b, uint64_t r, uint64_t r_inv_neg) {
    u128 t = (u128)a * (u128)b;
    uint64_t m = (uint64_t)t * r_inv_neg;
    u128 u = (t + (u128)m * (u128)r) >> 64;
    uint64_t res = (uint64_t)u;
    return res >= r ? res - r : res;
}

static inline uint64_t canon_fast(uint64_t s, uint64_t r, uint64_t r_inv_neg, uint64_t lamR, uint64_t lam2R) {
    uint64_t a = mont_mul(s, lamR, r, r_inv_neg);
    uint64_t b = mont_mul(s, lam2R, r, r_inv_neg);
    uint64_t m = s;
    uint64_t rs = r - s;
    if (s != 0 && rs < m) m = rs;
    if (a != 0) {
        uint64_t ra = r - a;
        uint64_t v = a < ra ? a : ra;
        if (v < m) m = v;
    }
    if (b != 0) {
        uint64_t rb = r - b;
        uint64_t v = b < rb ? b : rb;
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
    uint64_t lag2_200k, esc_200k;
    uint64_t lag2_4m, esc_4m;
    uint64_t lag2_8m, esc_8m;
    uint64_t lag2_16m, esc_16m;
    uint32_t detp_any;
    uint64_t dets_any;
    uint32_t detp_le12;
    uint64_t dets_le12;
} Job;

static Job *g_jobs;
static int g_njobs;
static int g_next;
static pthread_mutex_t g_mtx = PTHREAD_MUTEX_INITIALIZER;

static void run_job(Job *jb) {
    uint64_t r = jb->r;
    uint64_t lam = jb->lam;
    uint64_t lam2 = (uint64_t)(((u128)lam * (u128)lam) % (u128)r);
    /* Montgomery R = 2^64 mod r; lamR = lam * R mod r so mont_mul(s, lamR) == s * lam mod r! */
    uint64_t r_inv_neg = (uint64_t)(0ULL - inv_mod_2_64(r));
    uint64_t R = (uint64_t)((((u128)1) << 64) % (u128)r);
    uint64_t lamR = (uint64_t)(((u128)lam * (u128)R) % (u128)r);
    uint64_t lam2R = (uint64_t)(((u128)lam2 * (u128)R) % (u128)r);

    int J = jb->J;
    uint64_t jmask = (uint64_t)(J - 1);
    uint64_t base = 19562026ULL
        ^ (((uint64_t)jb->curve + 1ULL) * M1)
        ^ ((uint64_t)J * M2)
        ^ (((uint64_t)jb->table + 1ULL) * M3);
    uint64_t ca = mix64(base ^ CA_CONST);
    uint64_t cb = mix64(rotl64(base, 23) ^ CB_CONST);

    uint64_t offs[256];
    for (int jj = 0; jj < J; jj++) {
        uint64_t h1 = mix64(ca ^ (((uint64_t)jj + 1ULL) * M5));
        uint64_t h2 = mix64(cb ^ (((uint64_t)jj + 1ULL) * M6));
        uint64_t v = (h1 ^ h2) % r;
        if (v == 0) v = 1;
        offs[jj] = v;
    }

    uint64_t s0raw = mix64(ca ^ rotl64(cb, 17) ^ jb->start_const);
    uint64_t s = 1ULL + (s0raw % (r - 1ULL));
    uint64_t state = canon_fast(s, r, r_inv_neg, lamR, lam2R);

    uint64_t hist[16] = {0};
    int hp = 0;
    int hist_len = 0;
    uint64_t last_idx = 0;

    uint64_t rec[128] = {0};
    int rp = 0;
    int rec_len = 0;
    uint32_t match_run[65] = {0};

    uint32_t detp_any = 0, detp_le12 = 0;
    uint64_t dets_any = 0, dets_le12 = 0;
    uint64_t lag2_tot = 0, esc_tot = 0;
    uint64_t l200 = 0, e200 = 0, l4m = 0, e4m = 0, l8m = 0, e8m = 0;

    for (uint64_t step = 1; step <= STEPS; step++) {
        int lim = hist_len < 12 ? hist_len : 12;
        int found = 0;
        for (int l = 2; l <= lim; l++) {
            /* hist[(hp - l) & 15] holds state from l steps ago */
            if (hist[(hp - l) & 15] == state) {
                found = l;
                break;
            }
        }
        uint64_t idx;
        if (found) {
            idx = (last_idx + 1ULL) & jmask;
            esc_tot++;
            if (found == 2) lag2_tot++;
        } else {
            idx = mix64(state) & jmask;
        }
        uint64_t sum = state + offs[idx];
        if (sum >= r) sum -= r;
        uint64_t next = canon_fast(sum, r, r_inv_neg, lamR, lam2R);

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

        if (step == 200000ULL) { l200 = lag2_tot; e200 = esc_tot; }
        else if (step == 4000000ULL) { l4m = lag2_tot; e4m = esc_tot; }
        else if (step == 8000000ULL) { l8m = lag2_tot; e8m = esc_tot; }

        /* Passive sustained-3P period detector (P=1..64) using ring buffer */
        rec[rp & 127] = state;
        if (rec_len < 65) rec_len++;
        if (detp_any == 0 || detp_le12 == 0) {
            int pmax = rec_len - 1;
            if (pmax > 64) pmax = 64;
            for (int p = 1; p <= pmax; p++) {
                if (state == rec[(rp - p) & 127]) {
                    uint32_t mr = ++match_run[p];
                    if (mr >= (uint32_t)(3 * p)) {
                        if (detp_any == 0) { detp_any = (uint32_t)p; dets_any = step; }
                        if (p <= 12 && detp_le12 == 0) { detp_le12 = (uint32_t)p; dets_le12 = step; }
                    }
                } else {
                    match_run[p] = 0;
                }
            }
        }
        rp++;
    }

    jb->lag2_200k = l200; jb->esc_200k = e200;
    jb->lag2_4m = l4m; jb->esc_4m = e4m;
    jb->lag2_8m = l8m; jb->esc_8m = e8m;
    jb->lag2_16m = lag2_tot; jb->esc_16m = esc_tot;
    jb->detp_any = detp_any; jb->dets_any = dets_any;
    jb->detp_le12 = detp_le12; jb->dets_le12 = dets_le12;
}

static void *worker(void *arg) {
    (void)arg;
    for (;;) {
        int i;
        pthread_mutex_lock(&g_mtx);
        i = g_next++;
        pthread_mutex_unlock(&g_mtx);
        if (i >= g_njobs) break;
        run_job(&g_jobs[i]);
    }
    return NULL;
}

int main(int argc, char **argv) {
    int nthreads = argc >= 2 ? atoi(argv[1]) : 12;
    if (nthreads < 1) nthreads = 1;
    int cap = 2048;
    g_jobs = (Job *)malloc((size_t)cap * sizeof(Job));
    g_njobs = 0;
    char line[512];
    while (fgets(line, sizeof(line), stdin)) {
        if (line[0] == '\n' || line[0] == '#') continue;
        if (g_njobs == cap) {
            cap *= 2;
            g_jobs = (Job *)realloc(g_jobs, (size_t)cap * sizeof(Job));
        }
        Job *jb = &g_jobs[g_njobs++];
        memset(jb, 0, sizeof(*jb));
        int parsed = sscanf(line, "%d %d %d %d %d %llu %llu %llx",
            &jb->id, &jb->curve, &jb->J, &jb->table, &jb->salt_idx,
            (unsigned long long *)&jb->r,
            (unsigned long long *)&jb->lam,
            (unsigned long long *)&jb->start_const);
        if (parsed != 8) { fprintf(stderr, "bad line: %s\n", line); return 1; }
    }
    g_next = 0;
    pthread_t *th = (pthread_t *)malloc((size_t)nthreads * sizeof(pthread_t));
    for (int t = 0; t < nthreads; t++) pthread_create(&th[t], NULL, worker, NULL);
    for (int t = 0; t < nthreads; t++) pthread_join(th[t], NULL);
    free(th);
    for (int i = 0; i < g_njobs; i++) {
        Job *jb = &g_jobs[i];
        printf("%d %d %d %d %d %llu %llu %llu %llu %llu %llu %llu %llu %u %llu %u %llu\n",
            jb->id, jb->curve, jb->J, jb->table, jb->salt_idx,
            (unsigned long long)jb->lag2_200k, (unsigned long long)jb->esc_200k,
            (unsigned long long)jb->lag2_4m, (unsigned long long)jb->esc_4m,
            (unsigned long long)jb->lag2_8m, (unsigned long long)jb->esc_8m,
            (unsigned long long)jb->lag2_16m, (unsigned long long)jb->esc_16m,
            jb->detp_any, (unsigned long long)jb->dets_any,
            jb->detp_le12, (unsigned long long)jb->dets_le12);
    }
    free(g_jobs);
    return 0;
}
