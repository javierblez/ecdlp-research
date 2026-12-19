/*
 * T-2048 fresh no-peer-code C11 implementation of the scalar-class G6 walk
 * for prospective third-salt (seed 2) replication of the h_mid lag-2 hazard score.
 *
 * Model: mu6 orbits in Z_r canonicalized to minimum numeric representative;
 * natural index = SplitMix64 mix64(canonical) & (J - 1); index+1 escape on a
 * repeat at lag 2..12 with history reset to the escape source state; 16M additions.
 * Runs all 118 selections under seed 0 (START0), seed 1 (SALT1), and a fresh
 * independent seed 2 (SALT2 = 0x53414c545f323034ULL = ASCII "SALT_204").
 */
#include <inttypes.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define M1 UINT64_C(0x9e3779b97f4a7c15)
#define M2 UINT64_C(0xd1b54a32d192ed03)
#define M3 UINT64_C(0x94d049bb133111eb)
#define M4 UINT64_C(0xbf58476d1ce4e5b9)
#define M5 UINT64_C(0xdb4f0b9175ae2165)
#define M6 UINT64_C(0xa0761d6478bd642f)

#define CA_CONST     UINT64_C(0x63615f73656564)
#define CB_CONST     UINT64_C(0x63625f73656564)
#define START0_CONST UINT64_C(0x5354415254)
#define SALT1_CONST  UINT64_C(0x53414c545f323032)
#define SALT2_CONST  UINT64_C(0x53414c545f323034)

#define TOTAL_STEPS  UINT64_C(16000000)
#define WIN_SIZE     UINT64_C(1000000)
#define MAX_ROWS     256

static inline uint64_t rotl64(uint64_t x, unsigned k) {
    return (x << k) | (x >> (64u - k));
}

static inline uint64_t mix64(uint64_t z) {
    z += M1;
    z = (z ^ (z >> 30)) * M4;
    z = (z ^ (z >> 27)) * M3;
    return z ^ (z >> 31);
}

static inline uint64_t mulmod(uint64_t a, uint64_t b, uint64_t r) {
    return (uint64_t)(((__uint128_t)a * (__uint128_t)b) % (__uint128_t)r);
}

static inline uint64_t canon_mu6(uint64_t s, uint64_t r, uint64_t lam, uint64_t lam2) {
    uint64_t m = 0;
    if (s != 0) {
        uint64_t rs = r - s;
        m = (s < rs) ? s : rs;
    }
    uint64_t a = mulmod(s, lam, r);
    if (a != 0) {
        uint64_t ra = r - a;
        uint64_t v = (a < ra) ? a : ra;
        if (v < m) m = v;
    }
    uint64_t b = mulmod(s, lam2, r);
    if (b != 0) {
        uint64_t rb = r - b;
        uint64_t v = (b < rb) ? b : rb;
        if (v < m) m = v;
    }
    return m;
}

typedef struct {
    int idx;
    char label[32];
    char group[32];
    uint32_t curve;
    uint32_t J;
    uint32_t table;
    uint64_t r;
    uint64_t lam;
} Selection;

typedef struct {
    uint64_t start_state;
    uint64_t lag2_200k, esc_200k;
    uint64_t lag2_4m, esc_4m;
    uint64_t lag2_8m, esc_8m;
    uint64_t lag2_16m, esc_16m;
    uint64_t lag2_w[16];
    uint64_t esc_w[16];
    uint64_t g_min, g_p10, g_p25, g_p50, g_p75, g_p90, g_p95, g_p99, g_max;
    double g_mean;
    uint64_t g_cluster_max_J;
    uint64_t g_short_count;
    uint32_t detP_le12;
    uint64_t detS_le12;
    uint32_t detP_13_64;
    uint64_t detS_13_64;
    uint32_t detP_any;
    uint64_t detS_any;
} RunResult;

static int cmp_u32(const void *a, const void *b) {
    uint32_t x = *(const uint32_t *)a;
    uint32_t y = *(const uint32_t *)b;
    return (x > y) - (x < y);
}

static uint64_t nearest_rank_pct(const uint32_t *sorted, size_t n, size_t num, size_t den) {
    if (n == 0) return 0;
    size_t pos = (n * num + den - 1) / den;
    if (pos > 0) pos -= 1;
    if (pos >= n) pos = n - 1;
    return (uint64_t)sorted[pos];
}

static RunResult run_walk(const Selection *row, int seed) {
    RunResult out;
    memset(&out, 0, sizeof(out));

    const uint64_t r = row->r;
    const uint64_t lam = row->lam;
    const uint64_t lam2 = mulmod(lam, lam, r);
    if ((lam2 + lam + 1) % r != 0) {
        fprintf(stderr, "FATAL: lam^2+lam+1 != 0 mod r on idx=%d\n", row->idx);
        exit(2);
    }

    const uint32_t J = row->J;
    const uint64_t jmask = (uint64_t)(J - 1u);

    uint64_t base = UINT64_C(19562026)
        ^ (((uint64_t)row->curve + 1u) * M1)
        ^ ((uint64_t)J * M2)
        ^ (((uint64_t)row->table + 1u) * M3);
    uint64_t ca = mix64(base ^ CA_CONST);
    uint64_t cb = mix64(rotl64(base, 23) ^ CB_CONST);

    uint64_t offs[256];
    for (uint32_t jj = 0; jj < J; jj++) {
        uint64_t h1 = mix64(ca ^ (((uint64_t)jj + 1u) * M5));
        uint64_t h2 = mix64(cb ^ (((uint64_t)jj + 1u) * M6));
        uint64_t v = (h1 ^ h2) % r;
        if (v == 0) v = 1;
        offs[jj] = v;
    }

    uint64_t start_const = (seed == 0) ? START0_CONST : ((seed == 1) ? SALT1_CONST : SALT2_CONST);
    uint64_t s0raw = mix64(ca ^ rotl64(cb, 17) ^ start_const);
    uint64_t s = 1u + (s0raw % (r - 1u));
    uint64_t state = canon_mu6(s, r, lam, lam2);
    if (state == 0) {
        fprintf(stderr, "FATAL: zero start state on idx=%d seed=%d\n", row->idx, seed);
        exit(2);
    }
    out.start_state = state;

    uint64_t hist[12] = {0};
    int hist_len = 0;
    uint32_t last_idx = 0;

    /* Ring buffer of last 128 post-step canonical states for exact P=1..64 period detector */
    uint64_t ring[128] = {0};
    uint32_t ring_pos = 0;
    uint32_t rec_len = 0;
    uint32_t match_run[65] = {0};

    uint64_t lag2_tot = 0, esc_tot = 0;
    uint64_t last_escape = 0;
    uint64_t cur_cluster = 0, max_cluster = 0, short_count = 0;
    double gap_sum = 0.0;

    size_t cap = 131072;
    size_t ngaps = 0;
    uint32_t *gaps = (uint32_t *)malloc(cap * sizeof(uint32_t));
    if (!gaps) { fprintf(stderr, "OOM\n"); exit(3); }

    for (uint64_t step = 1; step <= TOTAL_STEPS; step++) {
        int lim = (hist_len < 12) ? hist_len : 12;
        int found = 0;
        for (int l = 2; l <= lim; l++) {
            if (hist[l - 1] == state) {
                found = l;
                break;
            }
        }

        uint32_t idx;
        if (found != 0) {
            idx = (last_idx + 1u) & (uint32_t)jmask;
            esc_tot++;
            if (found == 2) lag2_tot++;
            if (last_escape != 0) {
                uint32_t g = (uint32_t)(step - last_escape);
                if (ngaps == cap) {
                    cap *= 2;
                    gaps = (uint32_t *)realloc(gaps, cap * sizeof(uint32_t));
                    if (!gaps) { fprintf(stderr, "OOM\n"); exit(3); }
                }
                gaps[ngaps++] = g;
                gap_sum += (double)g;
                if (g <= J) {
                    cur_cluster++;
                    short_count++;
                    if (cur_cluster > max_cluster) max_cluster = cur_cluster;
                } else {
                    cur_cluster = 0;
                }
            }
            last_escape = step;
        } else {
            idx = (uint32_t)(mix64(state) & jmask);
        }

        uint64_t sum = state + offs[idx];
        if (sum >= r) sum -= r;
        uint64_t next = canon_mu6(sum, r, lam, lam2);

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

        if (found != 0) {
            size_t win = (size_t)((step - 1u) / WIN_SIZE);
            out.esc_w[win]++;
            if (found == 2) out.lag2_w[win]++;
        }

        if (step == 200000u) { out.lag2_200k = lag2_tot; out.esc_200k = esc_tot; }
        else if (step == 4000000u) { out.lag2_4m = lag2_tot; out.esc_4m = esc_tot; }
        else if (step == 8000000u) { out.lag2_8m = lag2_tot; out.esc_8m = esc_tot; }

        /* Passive sustained-3P period detector P=1..64 on canonical sequence */
        ring_pos = (ring_pos + 1u) & 127u;
        ring[ring_pos] = state;
        if (rec_len < 65u) rec_len++;

        uint32_t pmax = (rec_len > 1u) ? ((rec_len - 1u < 64u) ? (rec_len - 1u) : 64u) : 0u;
        for (uint32_t p = 1u; p <= pmax; p++) {
            if (ring[(ring_pos - p) & 127u] == state) {
                uint32_t mr = ++match_run[p];
                if (mr >= 3u * p) {
                    if (out.detP_any == 0) { out.detP_any = p; out.detS_any = step; }
                    if (p <= 12u && out.detP_le12 == 0) { out.detP_le12 = p; out.detS_le12 = step; }
                    if (p >= 13u && out.detP_13_64 == 0) { out.detP_13_64 = p; out.detS_13_64 = step; }
                }
            } else {
                match_run[p] = 0;
            }
        }
    }

    out.lag2_16m = lag2_tot;
    out.esc_16m = esc_tot;
    out.g_cluster_max_J = max_cluster;
    out.g_short_count = short_count;

    if (ngaps > 0) {
        qsort(gaps, ngaps, sizeof(uint32_t), cmp_u32);
        out.g_min = gaps[0];
        out.g_p10 = nearest_rank_pct(gaps, ngaps, 10, 100);
        out.g_p25 = nearest_rank_pct(gaps, ngaps, 25, 100);
        out.g_p50 = nearest_rank_pct(gaps, ngaps, 50, 100);
        out.g_p75 = nearest_rank_pct(gaps, ngaps, 75, 100);
        out.g_p90 = nearest_rank_pct(gaps, ngaps, 90, 100);
        out.g_p95 = nearest_rank_pct(gaps, ngaps, 95, 100);
        out.g_p99 = nearest_rank_pct(gaps, ngaps, 99, 100);
        out.g_max = gaps[ngaps - 1];
        out.g_mean = gap_sum / (double)ngaps;
    }
    free(gaps);
    return out;
}

typedef struct {
    int row_idx;
    int seed;
} Job;

static Selection g_rows[MAX_ROWS];
static int g_nrows = 0;
static Job g_jobs[MAX_ROWS * 3];
static RunResult g_res[MAX_ROWS * 3];
static int g_njobs = 0;
static int g_next_job = 0;
static pthread_mutex_t g_lock = PTHREAD_MUTEX_INITIALIZER;

static void *worker(void *arg) {
    (void)arg;
    for (;;) {
        pthread_mutex_lock(&g_lock);
        int k = g_next_job++;
        pthread_mutex_unlock(&g_lock);
        if (k >= g_njobs) break;
        g_res[k] = run_walk(&g_rows[g_jobs[k].row_idx], g_jobs[k].seed);
    }
    return NULL;
}

static int parse_inputs(const char *path) {
    FILE *f = fopen(path, "r");
    if (!f) { perror("fopen input"); return -1; }
    char line[1024];
    int ln = 0;
    while (fgets(line, sizeof(line), f)) {
        ln++;
        if (ln == 1) continue;
        if (line[0] == '\n' || line[0] == '\r' || line[0] == '\0') continue;
        Selection s;
        memset(&s, 0, sizeof(s));
        int n = sscanf(
            line,
            "%d,%31[^,],%31[^,],%" SCNu32 ",%" SCNu32 ",%" SCNu32 ",%" SCNu64 ",%" SCNu64,
            &s.idx, s.label, s.group, &s.curve, &s.J, &s.table, &s.r, &s.lam
        );
        if (n < 8) { fprintf(stderr, "Bad line %d\n", ln); fclose(f); return -1; }
        g_rows[g_nrows++] = s;
    }
    fclose(f);
    return g_nrows;
}

int main(int argc, char **argv) {
    const char *infile = (argc > 1) ? argv[1] : "inputs2048.tsv";
    const char *outfile = (argc > 2) ? argv[2] : "rows2048.csv";
    int nthreads = (argc > 3) ? atoi(argv[3]) : 20;
    if (nthreads < 1) nthreads = 1;
    if (nthreads > 64) nthreads = 64;

    if (parse_inputs(infile) <= 0) return 1;
    for (int i = 0; i < g_nrows; i++) {
        for (int s = 0; s < 3; s++) {
            g_jobs[g_njobs].row_idx = i;
            g_jobs[g_njobs].seed = s;
            g_njobs++;
        }
    }

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    pthread_t th[64];
    for (int t = 0; t < nthreads; t++) pthread_create(&th[t], NULL, worker, NULL);
    for (int t = 0; t < nthreads; t++) pthread_join(th[t], NULL);

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dt = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);

    FILE *out = fopen(outfile, "w");
    if (!out) { perror("fopen output"); return 1; }
    fprintf(out,
        "idx,seed,start_state,label,group,curve,J,table,r,lam,"
        "lag2_200k,esc_200k,lag2_4m,esc_4m,lag2_8m,esc_8m,lag2_16m,esc_16m,"
        "a_eff_4m,a_eff_8m,a_eff_16m,"
        "lag2_w0,lag2_w1,lag2_w2,lag2_w3,lag2_w4,lag2_w5,lag2_w6,lag2_w7,"
        "lag2_w8,lag2_w9,lag2_w10,lag2_w11,lag2_w12,lag2_w13,lag2_w14,lag2_w15,"
        "esc_w0,esc_w1,esc_w2,esc_w3,esc_w4,esc_w5,esc_w6,esc_w7,"
        "esc_w8,esc_w9,esc_w10,esc_w11,esc_w12,esc_w13,esc_w14,esc_w15,"
        "g_min,g_p10,g_p25,g_p50,g_p75,g_p90,g_p95,g_p99,g_max,g_mean,"
        "g_cluster_max_J,g_short_count,detP_le12,detS_le12,detP_13_64,detS_13_64,detP_any,detS_any\n");

    for (int k = 0; k < g_njobs; k++) {
        const Selection *row = &g_rows[g_jobs[k].row_idx];
        const int seed = g_jobs[k].seed;
        const RunResult *o = &g_res[k];
        double jd = (double)row->J;
        double a4 = (o->lag2_4m > 0) ? (4000000.0 / (jd * (double)o->lag2_4m)) : 1e30;
        double a8 = (o->lag2_8m > 0) ? (8000000.0 / (jd * (double)o->lag2_8m)) : 1e30;
        double a16 = (o->lag2_16m > 0) ? (16000000.0 / (jd * (double)o->lag2_16m)) : 1e30;

        fprintf(out,
            "%d,%d,%" PRIu64 ",%s,%s,%" PRIu32 ",%" PRIu32 ",%" PRIu32 ",%" PRIu64 ",%" PRIu64 ","
            "%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 ","
            "%.6f,%.6f,%.6f",
            row->idx, seed, o->start_state, row->label, row->group, row->curve, row->J, row->table, row->r, row->lam,
            o->lag2_200k, o->esc_200k, o->lag2_4m, o->esc_4m, o->lag2_8m, o->esc_8m, o->lag2_16m, o->esc_16m,
            a4, a8, a16);
        for (int w = 0; w < 16; w++) fprintf(out, ",%" PRIu64, o->lag2_w[w]);
        for (int w = 0; w < 16; w++) fprintf(out, ",%" PRIu64, o->esc_w[w]);
        fprintf(out,
            ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%.4f,"
            "%" PRIu64 ",%" PRIu64 ",%" PRIu32 ",%" PRIu64 ",%" PRIu32 ",%" PRIu64 ",%" PRIu32 ",%" PRIu64 "\n",
            o->g_min, o->g_p10, o->g_p25, o->g_p50, o->g_p75, o->g_p90, o->g_p95, o->g_p99, o->g_max, o->g_mean,
            o->g_cluster_max_J, o->g_short_count,
            o->detP_le12, o->detS_le12, o->detP_13_64, o->detS_13_64, o->detP_any, o->detS_any);
    }
    fclose(out);
    fprintf(stderr, "sim2048 done: jobs=%d threads=%d elapsed_s=%.2f\n", g_njobs, nthreads, dt);
    return 0;
}
