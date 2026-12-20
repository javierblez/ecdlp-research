/* Fresh no-peer-code scalar-class engine for T-2382.
 * W=16, negation canonical rep, J in {8,12,16,24,32,64}, DB in {4,10},
 * trail cap 20*2^DB, global cap 8*sqrt(r), DP mask 2^DB.
 * Modes: 0 plain (unfolded, lag2..4 index+1), 2 m2 (negation, lag2..4 index+1),
 * 3 m3 (m2 + full Markov-state lag-6/8 respawn), 4 m4 (m2 + 3-tier Brent respawn),
 * 5 m5 (negation, lag2..4 random escape).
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
typedef struct { uint32_t adds, dps, useless, escapes, cap_restarts, lag68, lag6, lag8, brent, lag2, lag3, lag4; uint8_t trapped, found, k_ok; } Out;

static inline uint64_t next_rng(uint64_t *rng) { *rng += 0x9E3779B97F4A7C15ULL; return sm64(*rng); }

static Out run_one(uint64_t r, uint64_t n, uint64_t seed, int J, int DB, int mode) {
    uint64_t JA[JMAX], JB[JMAX], JD[JMAX];
    for (int j = 0; j < J; j++) {
        uint64_t s = sm64(seed ^ (0x4A554D50ULL + (uint64_t)j * 0x100000001B3ULL));
        uint64_t ja = 1 + (sm64(s) % (r - 2));
        uint64_t jb = 1 + (sm64(s ^ 0xABCDEFULL) % (r - 2));
        JA[j] = ja; JB[j] = jb;
        JD[j] = (ja + (uint64_t)(((__uint128_t)jb * n) % r)) % r;
    }
    uint64_t ws_s[W], ws_a[W], ws_b[W], ws_rng[W], esc_rng[W];
    uint64_t h[W][12];
    uint16_t pe_hist[W];
    uint8_t pend_esc[W]; uint32_t since_dp[W];
    /* 3-tier Brent state on S_t = (rep, h[1], h[2], h[3], pend_esc) */
    uint64_t bpow[W][3], blam[W][3], bx[W][3], bh1[W][3], bh2[W][3], bh3[W][3];
    uint8_t bpe[W][3];
    uint64_t start_rng = seed ^ 0xA5A5A5A55A5A5A5AULL;
    uint64_t esc_seed = seed ^ 0x123456789ABCDEF0ULL;
    #define RESET_BRENT(w) do { for (int _t = 0; _t < 3; _t++) { bpow[w][_t]=1; blam[w][_t]=0; bx[w][_t]=ws_s[w]; bh1[w][_t]=h[w][1]; bh2[w][_t]=h[w][2]; bh3[w][_t]=h[w][3]; bpe[w][_t]=pend_esc[w]; } } while(0)
    #define RESET_W(w) do { \
        uint64_t _rng = start_rng; \
        uint64_t _a = 1 + (next_rng(&_rng) % (r - 2)); \
        uint64_t _b = 1 + (next_rng(&_rng) % (r - 2)); \
        start_rng = _rng; \
        ws_s[w] = (_a + (uint64_t)(((__uint128_t)_b * n) % r)) % r; \
        ws_a[w] = _a; ws_b[w] = _b; ws_rng[w] = _rng; \
        h[w][0] = ws_s[w]; for (int _k = 1; _k < 12; _k++) h[w][_k] = EMPTY; \
        pe_hist[w] = 0; pend_esc[w] = 0; since_dp[w] = 0; \
        RESET_BRENT(w); \
    } while(0)
    for (int w = 0; w < W; w++) {
        esc_rng[w] = sm64(esc_seed ^ ((uint64_t)(w + 1) * 0x9E3779B97F4A7C15ULL));
        RESET_W(w);
    }
    Tab dp; tab_init(&dp, DB <= 4 ? 4096 : 512);
    uint64_t dpmask = (1ULL << DB) - 1ULL;
    uint32_t cap_limit = 20U << DB;
    double sqrtr = sqrt((double)r);
    uint32_t gcap = (uint32_t)(8.0 * sqrtr);
    uint32_t adds = 0, dps = 0, useless = 0, escapes = 0, capr = 0, lag68 = 0, lag6 = 0, lag8 = 0, brent = 0;
    uint32_t lag2 = 0, lag3 = 0, lag4 = 0;
    uint8_t found = 0, k_ok = 0;
    while (!found && adds < gcap) {
        for (int w = 0; w < W && !found; w++) {
            uint64_t s = ws_s[w], a = ws_a[w], b = ws_b[w];
            if (mode != 0 && s > r - s) { s = r - s; a = (a == 0) ? 0 : (r - a); b = (b == 0) ? 0 : (r - b); }
            uint64_t rep = s;
            uint32_t base = (uint32_t)(sm64(rep ^ 0x9E3779B97F4A7C15ULL) % (uint64_t)J);
            uint32_t idx; int took_esc = 0;
            if (pend_esc[w]) {
                pend_esc[w] = 0; took_esc = 1; escapes++;
                if (mode == 5) { esc_rng[w] = (esc_rng[w] * 6364136223846793005ULL + 1442695040888963407ULL); idx = (uint32_t)((esc_rng[w] >> 33) % (uint64_t)J); }
                else idx = (base + 1U) % (uint32_t)J;
            } else idx = base;
            uint64_t ns = s + JD[idx]; if (ns >= r) ns -= r;
            uint64_t na = a + JA[idx]; if (na >= r) na -= r;
            uint64_t nb = b + JB[idx]; if (nb >= r) nb -= r;
            if (mode != 0 && ns > r - ns) { ns = r - ns; na = (na == 0) ? 0 : (r - na); nb = (nb == 0) ? 0 : (r - nb); }
            ws_s[w] = ns; ws_a[w] = na; ws_b[w] = nb;
            adds++; since_dp[w]++;
            uint64_t xr = ns;
            int is_dp = ((xr & dpmask) == 0ULL);
            if (is_dp) {
                dps++; since_dp[w] = 0;
                uint64_t a0 = 0, b0 = 0;
                if (tab_put(&dp, xr, na, nb, &a0, &b0)) {
                    if (b0 != nb) {
                        uint64_t num = (na >= a0) ? (na - a0) : (na + r - a0);
                        uint64_t den = (b0 >= nb) ? (b0 - nb) : (b0 + r - nb);
                        uint64_t krec = (uint64_t)(((__uint128_t)num * inv_mod(den, r)) % r);
                        found = 1; k_ok = (krec == n) ? 1 : 0;
                        break;
                    } else useless++;
                }
            }
            if (since_dp[w] >= cap_limit) { capr++; RESET_W(w); continue; }
            int hit2 = (h[w][1] == xr), hit3 = (h[w][2] == xr), hit4 = (h[w][3] == xr);
            if (hit2) lag2++; if (hit3) lag3++; if (hit4) lag4++;
            int hit24 = hit2 | hit3 | hit4;
            for (int k = 11; k >= 1; k--) h[w][k] = h[w][k - 1];
            h[w][0] = xr;
            pe_hist[w] = (uint16_t)(((pe_hist[w] << 1) | (uint16_t)hit24) & 0xFFFU);
            if (hit24) pend_esc[w] = 1;
            if (mode == 3) {
                int m6 = (h[w][0] == h[w][6]) & (h[w][1] == h[w][7]) & (h[w][2] == h[w][8]) & (h[w][3] == h[w][9])
                         & (((pe_hist[w] ^ (pe_hist[w] >> 6)) & 1U) == 0U) & (h[w][3] != EMPTY);
                int m8 = (h[w][0] == h[w][8]) & (h[w][1] == h[w][9]) & (h[w][2] == h[w][10]) & (h[w][3] == h[w][11])
                         & (((pe_hist[w] ^ (pe_hist[w] >> 8)) & 1U) == 0U) & (h[w][3] != EMPTY);
                if (m6 | m8) { lag68++; if (m6) lag6++; else lag8++; RESET_W(w); continue; }
            }
            if (mode == 4) {
                uint64_t found_per = 0;
                for (int t = 0; t < 3 && !found_per; t++) {
                    blam[w][t]++;
                    int match = (xr == bx[w][t]) && (h[w][1] == bh1[w][t]) && (h[w][2] == bh2[w][t])
                                && (h[w][3] == bh3[w][t]) && (pend_esc[w] == bpe[w][t]);
                    if (match) found_per = blam[w][t];
                    else if (blam[w][t] == bpow[w][t]) {
                        bx[w][t] = xr; bh1[w][t] = h[w][1]; bh2[w][t] = h[w][2]; bh3[w][t] = h[w][3]; bpe[w][t] = pend_esc[w];
                        if (t == 0) { if (bpow[w][t] < 64) bpow[w][t] <<= 1; }
                        else if (t == 1) { if (bpow[w][t] < 16384) bpow[w][t] <<= 1; }
                        else bpow[w][t] <<= 1;
                        blam[w][t] = 0;
                    }
                }
                if (found_per) { brent++; RESET_W(w); continue; }
            }
        }
    }
    tab_free(&dp);
    Out o = {adds, dps, useless, escapes, capr, lag68, lag6, lag8, brent, lag2, lag3, lag4,
             (uint8_t)(1 - found), found, k_ok};
    return o;
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: %s jobs.tsv threads out.tsv\n", argv[0]); return 2; }
    FILE *fi = fopen(argv[1], "r");
    if (!fi) { perror("jobs"); return 1; }
    typedef struct { int cell, pi, inst, J, DB, mode; uint64_t r, n, seed; } Job;
    size_t cap = 100000, nj = 0; Job *jobs = malloc(cap * sizeof(Job));
    char line[512];
    while (fgets(line, sizeof(line), fi)) {
        if (line[0] == '#' || line[0] == '\n') continue;
        Job jb; unsigned long long r_u, n_u, s_u;
        if (sscanf(line, "%d\t%d\t%d\t%d\t%d\t%d\t%llu\t%llu\t%llu",
                   &jb.cell, &jb.pi, &jb.inst, &jb.J, &jb.DB, &jb.mode, &r_u, &n_u, &s_u) == 9) {
            jb.r = r_u; jb.n = n_u; jb.seed = s_u;
            if (nj >= cap) { cap *= 2; jobs = realloc(jobs, cap * sizeof(Job)); }
            jobs[nj++] = jb;
        }
    }
    fclose(fi);
    Out *res = calloc(nj, sizeof(Out));
    int threads = atoi(argv[2]); if (threads < 1) threads = 1;
    double t0 = omp_get_wtime();
    #pragma omp parallel for schedule(dynamic, 64) num_threads(threads)
    for (size_t i = 0; i < nj; i++) {
        Job *jb = &jobs[i];
        res[i] = run_one(jb->r, jb->n, jb->seed, jb->J, jb->DB, jb->mode);
    }
    double dt = omp_get_wtime() - t0;
    uint64_t tot = 0, found = 0, kok = 0, trapped = 0;
    for (size_t i = 0; i < nj; i++) { tot += res[i].adds; found += res[i].found; kok += res[i].k_ok; trapped += res[i].trapped; }
    fprintf(stderr, "jobs=%zu threads=%d elapsed=%.2fs steps=%.3fB found=%llu k_ok=%llu trapped=%llu\n",
            nj, threads, dt, tot / 1e9, (unsigned long long)found, (unsigned long long)kok, (unsigned long long)trapped);
    FILE *fo = fopen(argv[3], "w");
    for (size_t i = 0; i < nj; i++) {
        Job *jb = &jobs[i]; Out *o = &res[i];
        fprintf(fo, "%d\t%d\t%d\t%d\t%d\t%d\t%u\t%u\t%u\t%u\t%u\t%u\t%u\t%u\t%u\t%u\t%u\t%u\t%u\t%u\t%u\n",
                jb->cell, jb->pi, jb->inst, jb->J, jb->DB, jb->mode,
                o->adds, o->dps, o->useless, o->escapes, o->cap_restarts, o->lag68, o->lag6, o->lag8, o->brent,
                o->lag2, o->lag3, o->lag4, o->trapped, o->found, o->k_ok);
    }
    fclose(fo);
    return 0;
}
