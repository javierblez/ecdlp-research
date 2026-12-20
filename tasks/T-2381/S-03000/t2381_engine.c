/* Fresh no-peer-code scalar-class engine for T-2381.
 * W=16 walkers, negation canonical representative, lag-2/3/4 detection,
 * DP mask 2^DB, per-walker cap floor(sqrt(r)), global cap cap_mult*sqrt(r).
 * Modes: 0 plain, 1 index+1, 2 hash(rep) no exclusion, 4 hash(rep)+exclusion.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <omp.h>

#define W 16
#define JMAX 64
#define EMPTY UINT64_MAX

static inline uint64_t sm64(uint64_t x) {
    x += 0x9E3779B97F4A7C15ULL;
    x = (x ^ (x >> 30)) * 0xBF58476D1CE4E5B9ULL;
    x = (x ^ (x >> 27)) * 0x94D049BB133111EBULL;
    return x ^ (x >> 31);
}
static uint64_t inv_mod(uint64_t a, uint64_t m) {
    int64_t t = 0, nt = 1, r = (int64_t)m, nr = (int64_t)(a % m);
    while (nr != 0) {
        int64_t q = r / nr;
        int64_t tmp = t - q * nt; t = nt; nt = tmp;
        tmp = r - q * nr; r = nr; nr = tmp;
    }
    if (t < 0) t += (int64_t)m;
    return (uint64_t)t;
}
typedef struct { uint64_t key, a, b; } Slot;
typedef struct { Slot *s; size_t cap, len; } Tab;
static void tab_init(Tab *t, size_t cap) {
    t->cap = cap; t->len = 0; t->s = malloc(cap * sizeof(Slot));
    for (size_t i = 0; i < cap; i++) t->s[i].key = EMPTY;
}
static void tab_free(Tab *t) { free(t->s); }
static void tab_grow(Tab *t) {
    size_t nc = t->cap * 2; Slot *ns = malloc(nc * sizeof(Slot));
    for (size_t i = 0; i < nc; i++) ns[i].key = EMPTY;
    size_t mask = nc - 1;
    for (size_t i = 0; i < t->cap; i++) if (t->s[i].key != EMPTY) {
        size_t idx = (size_t)((t->s[i].key * 0x9E3779B97F4A7C15ULL) >> 32) & mask;
        while (ns[idx].key != EMPTY) idx = (idx + 1) & mask;
        ns[idx] = t->s[i];
    }
    free(t->s); t->s = ns; t->cap = nc;
}
static inline int tab_put(Tab *t, uint64_t key, uint64_t a, uint64_t b, uint64_t *oa, uint64_t *ob) {
    if (t->len * 2 >= t->cap) tab_grow(t);
    size_t mask = t->cap - 1;
    size_t idx = (size_t)((key * 0x9E3779B97F4A7C15ULL) >> 32) & mask;
    for (;;) {
        uint64_t k = t->s[idx].key;
        if (k == key) { *oa = t->s[idx].a; *ob = t->s[idx].b; return 1; }
        if (k == EMPTY) { t->s[idx].key = key; t->s[idx].a = a; t->s[idx].b = b; t->len++; return 0; }
        idx = (idx + 1) & mask;
    }
}
typedef struct { uint32_t steps, dps, useless, lag2, lag3, lag4, capped; uint8_t trapped, found, k_ok; } Out;

static Out run_one(uint64_t r, uint64_t n, uint64_t seed, int J, int DB, int mode, int cap_mult) {
    int logJ = 0; while ((1 << logJ) < J) logJ++;
    uint32_t jmask = (uint32_t)(J - 1);
    int shift = 64 - logJ;
    uint64_t JA[JMAX], JB[JMAX], JD[JMAX];
    for (int j = 0; j < J; j++) {
        uint64_t s = sm64(seed ^ (0x4A554D50ULL + (uint64_t)j * 0x100000001B3ULL));
        uint64_t ja = 1 + (sm64(s) % (r - 2));
        uint64_t jb = 1 + (sm64(s ^ 0xABCDEFULL) % (r - 2));
        JA[j] = ja; JB[j] = jb;
        JD[j] = (ja + (uint64_t)(((__uint128_t)jb * n) % r)) % r;
    }
    uint64_t ws_s[W], ws_a[W], ws_b[W], ws_rng[W];
    uint64_t ws_h[W][4];
    uint32_t ws_steps[W];
    for (int i = 0; i < W; i++) {
        uint64_t rng = sm64(seed ^ (0x57414C4BULL + (uint64_t)i * 0x9E3779B97F4A7C15ULL));
        rng += 0x9E3779B97F4A7C15ULL; uint64_t a = 1 + (sm64(rng) % (r - 2));
        rng += 0x9E3779B97F4A7C15ULL; uint64_t b = 1 + (sm64(rng) % (r - 2));
        ws_s[i] = (a + (uint64_t)(((__uint128_t)b * n) % r)) % r;
        ws_a[i] = a; ws_b[i] = b; ws_rng[i] = rng;
        ws_h[i][0] = ws_h[i][1] = ws_h[i][2] = ws_h[i][3] = EMPTY;
        ws_steps[i] = 0;
    }
    Tab dp; tab_init(&dp, DB <= 4 ? 4096 : 256);
    uint64_t dpmask = (1ULL << DB) - 1ULL;
    double sqrtr = sqrt((double)r);
    uint32_t wcap = (uint32_t)sqrtr;
    uint32_t gcap = (uint32_t)((double)cap_mult * sqrtr);
    uint32_t steps = 0, dps = 0, useless = 0, lag2 = 0, lag3 = 0, lag4 = 0, capped = 0;
    uint8_t found = 0, k_ok = 0;
    while (!found && steps < gcap) {
        for (int i = 0; i < W && !found; i++) {
            uint64_t s = ws_s[i], a = ws_a[i], b = ws_b[i];
            if (mode != 0 && s > r - s) {
                s = r - s;
                a = (a == 0) ? 0 : (r - a);
                b = (b == 0) ? 0 : (r - b);
            }
            uint64_t rep = s;
            int cyc = 0;
            if (ws_h[i][1] == rep) { lag2++; cyc = 1; }
            else if (ws_h[i][2] == rep) { lag3++; cyc = 1; }
            else if (ws_h[i][3] == rep) { lag4++; cyc = 1; }
            if ((rep & dpmask) == 0ULL) {
                dps++;
                uint64_t a2 = 0, b2 = 0;
                if (tab_put(&dp, rep, a, b, &a2, &b2)) {
                    if ((a2 == a && b2 == b) || b == b2) useless++;
                    else {
                        uint64_t num = (a2 >= a) ? (a2 - a) : (a2 + r - a);
                        uint64_t den = (b >= b2) ? (b - b2) : (b + r - b2);
                        uint64_t krec = (uint64_t)(((__uint128_t)num * inv_mod(den, r)) % r);
                        found = 1; k_ok = (krec == n) ? 1 : 0;
                        break;
                    }
                }
            }
            uint32_t base = (uint32_t)(sm64(rep ^ 0x9E3779B97F4A7C15ULL) >> shift);
            uint32_t idx = base;
            if (cyc) {
                if (mode == 0 || mode == 1) idx = (base + 1U) & jmask;
                else if (mode == 2) idx = (uint32_t)(sm64(rep ^ 0xD1B54A32D192ED03ULL) >> shift);
                else {
                    uint32_t h = (uint32_t)(sm64(rep ^ 0xD1B54A32D192ED03ULL) >> shift);
                    idx = (h == base) ? ((base + 1U) & jmask) : h;
                }
            }
            uint64_t ns = s + JD[idx]; if (ns >= r) ns -= r;
            uint64_t na = a + JA[idx]; if (na >= r) na -= r;
            uint64_t nb = b + JB[idx]; if (nb >= r) nb -= r;
            ws_s[i] = ns; ws_a[i] = na; ws_b[i] = nb;
            ws_h[i][3] = ws_h[i][2]; ws_h[i][2] = ws_h[i][1]; ws_h[i][1] = ws_h[i][0]; ws_h[i][0] = rep;
            ws_steps[i]++; steps++;
            if (ws_steps[i] >= wcap) {
                capped++;
                uint64_t rng = ws_rng[i];
                rng += 0x9E3779B97F4A7C15ULL; uint64_t a2 = 1 + (sm64(rng) % (r - 2));
                rng += 0x9E3779B97F4A7C15ULL; uint64_t b2 = 1 + (sm64(rng) % (r - 2));
                ws_s[i] = (a2 + (uint64_t)(((__uint128_t)b2 * n) % r)) % r;
                ws_a[i] = a2; ws_b[i] = b2; ws_rng[i] = rng;
                ws_h[i][0] = ws_h[i][1] = ws_h[i][2] = ws_h[i][3] = EMPTY;
                ws_steps[i] = 0;
            }
        }
    }
    tab_free(&dp);
    Out o = {steps, dps, useless, lag2, lag3, lag4, capped, (uint8_t)(1 - found), found, k_ok};
    return o;
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: %s jobs.tsv threads out.tsv\n", argv[0]); return 2; }
    FILE *fi = fopen(argv[1], "r");
    if (!fi) { perror("jobs"); return 1; }
    typedef struct { int cell, pi, inst, J, DB, mode, capmult; uint64_t r, n, seed; } Job;
    size_t cap = 40000, nj = 0; Job *jobs = malloc(cap * sizeof(Job));
    char line[512];
    while (fgets(line, sizeof(line), fi)) {
        if (line[0] == '#' || line[0] == '\n') continue;
        Job jb; unsigned long long r_u, n_u, s_u;
        if (sscanf(line, "%d\t%d\t%d\t%d\t%d\t%d\t%llu\t%llu\t%llu\t%d",
                   &jb.cell, &jb.pi, &jb.inst, &jb.J, &jb.DB, &jb.mode, &r_u, &n_u, &s_u, &jb.capmult) == 10) {
            jb.r = r_u; jb.n = n_u; jb.seed = s_u;
            if (nj >= cap) { cap *= 2; jobs = realloc(jobs, cap * sizeof(Job)); }
            jobs[nj++] = jb;
        }
    }
    fclose(fi);
    Out *res = calloc(nj, sizeof(Out));
    int threads = atoi(argv[2]); if (threads < 1) threads = 1;
    double t0 = omp_get_wtime();
    #pragma omp parallel for schedule(dynamic, 32) num_threads(threads)
    for (size_t i = 0; i < nj; i++) {
        Job *jb = &jobs[i];
        res[i] = run_one(jb->r, jb->n, jb->seed, jb->J, jb->DB, jb->mode, jb->capmult);
    }
    double dt = omp_get_wtime() - t0;
    uint64_t tot = 0, found = 0, kok = 0, trapped = 0;
    for (size_t i = 0; i < nj; i++) { tot += res[i].steps; found += res[i].found; kok += res[i].k_ok; trapped += res[i].trapped; }
    fprintf(stderr, "jobs=%zu threads=%d elapsed=%.2fs steps=%.3fB found=%llu k_ok=%llu trapped=%llu\n",
            nj, threads, dt, tot / 1e9, (unsigned long long)found, (unsigned long long)kok, (unsigned long long)trapped);
    FILE *fo = fopen(argv[3], "w");
    for (size_t i = 0; i < nj; i++) {
        Job *jb = &jobs[i]; Out *o = &res[i];
        fprintf(fo, "%d\t%d\t%d\t%d\t%d\t%d\t%u\t%u\t%u\t%u\t%u\t%u\t%u\t%u\t%u\t%u\n",
                jb->cell, jb->pi, jb->inst, jb->J, jb->DB, jb->mode,
                o->steps, o->dps, o->useless, o->lag2, o->lag3, o->lag4, o->capped,
                o->trapped, o->found, o->k_ok);
    }
    fclose(fo);
    return 0;
}
