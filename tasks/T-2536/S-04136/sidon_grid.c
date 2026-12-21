/*
 * Independent T-2536 grid.
 * Modular Sidon sets contain 0. Matched random m-sets also contain 0.
 * Directed |lambda_2| uses the complex DFT modulus.
 * Symmetric walk uses S union (-S); its DFT is real, and the reported
 * modulus is the maximum absolute real part divided by the symmetrized size.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t splitmix64(uint64_t *state) {
    uint64_t z = (*state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static int is_sidon(const int *S, int m, int r) {
    unsigned char *seen = (unsigned char *)calloc((size_t)r, 1);
    for (int i = 0; i < m; i++) {
        for (int j = 0; j < m; j++) {
            if (i == j) continue;
            int d = S[i] - S[j];
            if (d < 0) d += r;
            if (seen[d]) { free(seen); return 0; }
            seen[d] = 1;
        }
    }
    free(seen);
    return 1;
}

static int greedy_sidon(int r, int m, uint64_t seed, int *S) {
    uint64_t st = seed;
    unsigned char *used = (unsigned char *)calloc((size_t)r, 1);
    unsigned char *inS = (unsigned char *)calloc((size_t)r, 1);
    int *cand = (int *)malloc((size_t)r * sizeof(int));
    S[0] = 0;
    inS[0] = 1;
    int n = 1;
    while (n < m) {
        int nc = 0;
        for (int x = 1; x < r; x++) if (!inS[x]) {
            int ok = 1;
            int fresh[128];
            int nf = 0;
            for (int i = 0; i < n; i++) {
                int d1 = x - S[i]; if (d1 < 0) d1 += r;
                int d2 = S[i] - x; if (d2 < 0) d2 += r;
                if (d1 == d2 || used[d1] || used[d2]) { ok = 0; break; }
                for (int t = 0; t < nf; t++) if (fresh[t] == d1 || fresh[t] == d2) { ok = 0; break; }
                if (!ok) break;
                fresh[nf++] = d1;
                fresh[nf++] = d2;
            }
            if (ok) cand[nc++] = x;
        }
        if (nc == 0) break;
        int x = cand[splitmix64(&st) % (uint64_t)nc];
        for (int i = 0; i < n; i++) {
            int d1 = x - S[i]; if (d1 < 0) d1 += r;
            int d2 = S[i] - x; if (d2 < 0) d2 += r;
            used[d1] = used[d2] = 1;
        }
        inS[x] = 1;
        S[n++] = x;
    }
    free(used); free(inS); free(cand);
    return n == m && is_sidon(S, m, r);
}

static int excess(const int *S, int m, int r) {
    unsigned short *cnt = (unsigned short *)calloc((size_t)r, sizeof(unsigned short));
    int sc = 0;
    for (int i = 0; i < m; i++) for (int j = 0; j < m; j++) if (i != j) {
        int d = S[i] - S[j]; if (d < 0) d += r;
        if (cnt[d]) sc++;
        cnt[d]++;
    }
    free(cnt);
    return sc;
}

static int repair_sidon(int r, int m, uint64_t seed, int *S, int steps) {
    uint64_t st = seed;
    unsigned char *inS = (unsigned char *)calloc((size_t)r, 1);
    /* seed from the longest greedy Sidon prefix, then pad */
    unsigned char *used = (unsigned char *)calloc((size_t)r, 1);
    int *cand = (int *)malloc((size_t)r * sizeof(int));
    S[0] = 0; inS[0] = 1;
    int n = 1;
    while (n < m) {
        int nc = 0;
        for (int x = 1; x < r; x++) if (!inS[x]) {
            int ok = 1;
            for (int i = 0; i < n; i++) {
                int d1 = x - S[i]; if (d1 < 0) d1 += r;
                int d2 = S[i] - x; if (d2 < 0) d2 += r;
                if (d1 == d2 || used[d1] || used[d2]) { ok = 0; break; }
            }
            if (ok) cand[nc++] = x;
        }
        if (nc == 0) break;
        int x = cand[splitmix64(&st) % (uint64_t)nc];
        for (int i = 0; i < n; i++) {
            int d1 = x - S[i]; if (d1 < 0) d1 += r;
            int d2 = S[i] - x; if (d2 < 0) d2 += r;
            used[d1] = used[d2] = 1;
        }
        inS[x] = 1; S[n++] = x;
    }
    while (n < m) {
        int x = 1 + (int)(splitmix64(&st) % (uint64_t)(r - 1));
        if (!inS[x]) { inS[x] = 1; S[n++] = x; }
    }
    int sc = excess(S, m, r);
    for (int step = 0; step < steps && sc > 0; step++) {
        int idx = 1 + (int)(splitmix64(&st) % (uint64_t)(m - 1));
        int old = S[idx];
        inS[old] = 0;
        int best_x = old, best_sc = 1 << 30, ties = 0;
        for (int x = 1; x < r; x++) {
            if (inS[x]) continue;
            S[idx] = x;
            int nsc = excess(S, m, r);
            if (nsc < best_sc) { best_sc = nsc; best_x = x; ties = 1; }
            else if (nsc == best_sc) {
                ties++;
                if ((splitmix64(&st) % (uint64_t)ties) == 0) best_x = x;
            }
        }
        if (best_sc > sc && (splitmix64(&st) & 15) != 0) { best_x = old; best_sc = sc; }
        S[idx] = best_x; inS[best_x] = 1;
        sc = best_sc;
    }
    free(inS); free(used); free(cand);
    return sc == 0 && is_sidon(S, m, r);
}

static int build_sidon(int r, int m, uint64_t seed, int *S) {
    if ((long long)m * (m - 1) > (long long)(r - 1)) return 0;
    for (int t = 0; t < 400; t++) {
        if (greedy_sidon(r, m, seed + (uint64_t)t * 0x9e3779b97f4a7c15ULL, S)) return 1;
    }
    /* Dense m=32 cells are repaired offline; the grid pass uses greedy Sidon sets. */
    (void)repair_sidon;
    return 0;
}

static void random_set(int r, int m, uint64_t *st, int *out) {
    unsigned char *in = (unsigned char *)calloc((size_t)r, 1);
    out[0] = 0; in[0] = 1;
    int n = 1;
    while (n < m) {
        int x = 1 + (int)(splitmix64(st) % (uint64_t)(r - 1));
        if (!in[x]) { in[x] = 1; out[n++] = x; }
    }
    free(in);
}

static int symmetrize(const int *S, int m, int r, int *out) {
    unsigned char *in = (unsigned char *)calloc((size_t)r, 1);
    int n = 0;
    for (int i = 0; i < m; i++) {
        int a = S[i] % r; if (a < 0) a += r;
        int b = (r - a) % r;
        if (!in[a]) { in[a] = 1; out[n++] = a; }
        if (!in[b]) { in[b] = 1; out[n++] = b; }
    }
    free(in);
    return n;
}

static double lambda2_dir(const int *S, int m, int r) {
    double best = 0.0;
    for (int k = 1; k < r; k++) {
        double re = 0.0, im = 0.0;
        for (int i = 0; i < m; i++) {
            double ang = 2.0 * M_PI * (double)((k * S[i]) % r) / (double)r;
            re += cos(ang);
            im += sin(ang);
        }
        double mag = hypot(re, im) / (double)m;
        if (mag > best) best = mag;
    }
    return best;
}

static double lambda2_sym(const int *S, int n, int r) {
    double best = 0.0;
    for (int k = 1; k < r; k++) {
        double re = 0.0;
        for (int i = 0; i < n; i++) {
            double ang = 2.0 * M_PI * (double)((k * S[i]) % r) / (double)r;
            re += cos(ang);
        }
        double mag = fabs(re) / (double)n;
        if (mag > best) best = mag;
    }
    return best;
}

static void print_set(const int *S, int m) {
    for (int i = 0; i < m; i++) {
        if (i) putchar(',');
        printf("%d", S[i]);
    }
}

int main(int argc, char **argv) {
    int primes[] = {
        977,983,991,997,1009,1013,1019,1021,
        4027,4049,4051,4057,4073,4079,4091,4093,
        8209,8219,8221,8231,8233,8237,8243,8263
    };
    int ms[] = {8, 16, 32};
    int nsidon = 8;
    int nrand = 100;
    int only_r = argc > 1 ? atoi(argv[1]) : 0;
    int only_m = argc > 2 ? atoi(argv[2]) : 0;
    for (int pi = 0; pi < 24; pi++) {
        int r = primes[pi];
        if (only_r && r != only_r) continue;
        for (int mi = 0; mi < 3; mi++) {
            int m = ms[mi];
            if (only_m && m != only_m) continue;
            int S[64], SY[128], R[64], RY[128];
            int got = 0;
            int sidon_sets[8][64];
            if ((long long)m * (m - 1) <= (long long)(r - 1)) {
                for (int s = 0; s < nsidon; s++) {
                    uint64_t seed = 0x51D000ULL ^ ((uint64_t)r << 20) ^ ((uint64_t)m << 8) ^ (uint64_t)s;
                    if (!build_sidon(r, m, seed, sidon_sets[s])) break;
                    got++;
                }
            }
            if (got == 0) {
                printf("CELL %d %d 0 0\n", r, m);
                fflush(stdout);
                fprintf(stderr, "infeasible r=%d m=%d pigeon=%d\n", r, m,
                        (long long)m * (m - 1) > (long long)(r - 1));
                continue;
            }
            printf("CELL %d %d 1 %d\n", r, m, got);
            for (int s = 0; s < got; s++) {
                memcpy(S, sidon_sets[s], (size_t)m * sizeof(int));
                int nsym = symmetrize(S, m, r, SY);
                printf("S %.12f %.12f %d ", lambda2_dir(S, m, r), lambda2_sym(SY, nsym, r), nsym);
                print_set(S, m);
                printf("\n");
            }
            for (int t = 0; t < nrand; t++) {
                uint64_t st = 0xA11CEULL ^ ((uint64_t)r << 20) ^ ((uint64_t)m << 8) ^ (uint64_t)t;
                random_set(r, m, &st, R);
                int nsym = symmetrize(R, m, r, RY);
                printf("R %.12f %.12f ", lambda2_dir(R, m, r), lambda2_sym(RY, nsym, r));
                print_set(R, m);
                printf("\n");
            }
            fflush(stdout);
            fprintf(stderr, "done r=%d m=%d sidon=%d\n", r, m, got);
        }
    }
    return 0;
}
