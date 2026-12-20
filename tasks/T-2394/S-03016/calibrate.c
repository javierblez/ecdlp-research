#define _POSIX_C_SOURCE 200809L
#include <math.h>
#include <omp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t u64;
typedef unsigned __int128 u128;
#define W 16
#define J 64
#define DB 8
#define DP_BITS 14
#define DP_SIZE (1u << DP_BITS)
#define MAXM 8

typedef struct { char id[32]; int bits, index; u64 p, a, b, r, px, py, seed; } Curve;
typedef struct { u64 x, y; int inf; } Point;
typedef struct { u64 x, a, b; uint8_t used; } DPEntry;

static inline u64 addmod(u64 a, u64 b, u64 p) { u64 s = a + b; return s >= p ? s - p : s; }
static inline u64 submod(u64 a, u64 b, u64 p) { return a >= b ? a - b : a + p - b; }
static inline u64 mulmod(u64 a, u64 b, u64 p) { return (u64)(((u128)a * b) % p); }
static u64 powmod(u64 a, u64 e, u64 p) {
    u64 r = 1 % p;
    while (e) { if (e & 1) r = mulmod(r, a, p); a = mulmod(a, a, p); e >>= 1; }
    return r;
}
static inline u64 invmod(u64 a, u64 p) { return powmod(a, p - 2, p); }
static u64 splitmix(u64 *s) {
    u64 z = (*s += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}
static u64 mix64(u64 z) {
    z += 0x9E3779B97F4A7C15ULL;
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}
static Point padd(Point A, Point B, u64 p, u64 curve_a, u64 *work) {
    if (A.inf) return B;
    if (B.inf) return A;
    u64 lambda;
    if (A.x == B.x) {
        if (addmod(A.y, B.y, p) == 0) return (Point){0, 0, 1};
        u64 xx = mulmod(A.x, A.x, p);
        lambda = mulmod(addmod(mulmod(3, xx, p), curve_a, p), invmod(addmod(A.y, A.y, p), p), p);
    } else {
        lambda = mulmod(submod(B.y, A.y, p), invmod(submod(B.x, A.x, p), p), p);
    }
    u64 x = submod(submod(mulmod(lambda, lambda, p), A.x, p), B.x, p);
    u64 y = submod(mulmod(lambda, submod(A.x, x, p), p), A.y, p);
    (*work)++;
    return (Point){x, y, 0};
}
static Point pmul(u64 k, Point P, u64 p, u64 curve_a, u64 *work) {
    Point R = {0, 0, 1};
    while (k) {
        if (k & 1) R = padd(R, P, p, curve_a, work);
        P = padd(P, P, p, curve_a, work);
        k >>= 1;
    }
    return R;
}
static inline int peq(Point A, Point B) {
    return A.inf == B.inf && (A.inf || (A.x == B.x && A.y == B.y));
}
static void rho_step(Point *X, u64 *a, u64 *b, const Curve *cv,
                     const Point jumps[J], const u64 ju[J], const u64 jv[J], u64 *adds) {
    int j = (int)(mix64(X->x) & (J - 1));
    *X = padd(*X, jumps[j], cv->p, cv->a, adds);
    *a = addmod(*a, ju[j], cv->r);
    *b = addmod(*b, jv[j], cv->r);
}

static u64 rho(const Curve *cv, Point Q, u64 seed, u64 *setup_out) {
    Point base = {cv->px, cv->py, 0}, jumps[J];
    u64 ju[J], jv[J], setup = 0, rng = seed, adds = 0;
    for (int j = 0; j < J; j++) {
        ju[j] = 1 + splitmix(&rng) % (cv->r - 1);
        jv[j] = 1 + splitmix(&rng) % (cv->r - 1);
        jumps[j] = padd(pmul(ju[j], base, cv->p, cv->a, &setup),
                        pmul(jv[j], Q, cv->p, cv->a, &setup), cv->p, cv->a, &setup);
    }
    u64 cap = (u64)(200.0 * sqrt((double)cv->r)) + 5000;
    int solved = 0;
    while (adds < cap && !solved) {
        u64 a0 = 1 + splitmix(&rng) % (cv->r - 1);
        u64 b0 = 1 + splitmix(&rng) % (cv->r - 1);
        Point initial = padd(pmul(a0, base, cv->p, cv->a, &setup),
                             pmul(b0, Q, cv->p, cv->a, &setup), cv->p, cv->a, &setup);
        Point tortoise = initial, hare = initial;
        u64 at = a0, bt = b0, ah = a0, bh = b0;
        u64 power = 1, lambda = 1;
        rho_step(&hare, &ah, &bh, cv, jumps, ju, jv, &adds);
        while (adds < cap) {
            if (power == lambda) {
                tortoise = hare; at = ah; bt = bh;
                power <<= 1; lambda = 0;
            }
            rho_step(&hare, &ah, &bh, cv, jumps, ju, jv, &adds);
            lambda++;
            if (peq(tortoise, hare)) {
                u64 numerator = submod(at, ah, cv->r);
                u64 denominator = submod(bh, bt, cv->r);
                if (denominator) {
                    u64 candidate = mulmod(numerator, invmod(denominator, cv->r), cv->r);
                    u64 check_work = 0;
                    Point check = pmul(candidate, base, cv->p, cv->a, &check_work);
                    if (peq(check, Q)) { solved = 1; break; }
                }
                break;
            }
        }
    }
    *setup_out += setup;
    return solved ? adds : UINT64_MAX;
}

int main(int argc, char **argv) {
    if (argc < 4 || argc > 5) {
        fprintf(stderr, "usage: %s curves.tsv trials threads [output.csv]\n", argv[0]);
        return 2;
    }
    int trials = atoi(argv[2]), threads = atoi(argv[3]);
    const char *outpath = argc == 5 ? argv[4] : NULL;
    FILE *input = fopen(argv[1], "r");
    if (!input) return 2;
    char header[512];
    if (!fgets(header, sizeof(header), input)) return 2;
    Curve curves[12];
    int nc = 0;
    while (nc < 12 && fscanf(input, "%31s %d %d %llu %llu %llu %llu %llu %llu %llu",
           curves[nc].id, &curves[nc].bits, &curves[nc].index,
           (unsigned long long *)&curves[nc].p, (unsigned long long *)&curves[nc].a,
           (unsigned long long *)&curves[nc].b, (unsigned long long *)&curves[nc].r,
           (unsigned long long *)&curves[nc].px, (unsigned long long *)&curves[nc].py,
           (unsigned long long *)&curves[nc].seed) == 10) nc++;
    fclose(input);
    if (nc != 12) return 2;
    FILE *out = outpath ? fopen(outpath, "w") : stdout;
    if (!out) return 2;
    fprintf(out, "curve,m,trial,atom,n,k_hybrid,k_uniform,checks,adds_hybrid,adds_uniform,setup_hybrid,setup_uniform,ok_hybrid,ok_uniform,weights\n");
    #pragma omp parallel for num_threads(threads) schedule(dynamic, 1)
    for (int ci = 0; ci < nc * 3; ci++) {
        int curve_idx = ci / 3, mi = ci % 3, m = mi == 0 ? 2 : mi == 1 ? 4 : 8;
        const Curve *cv = &curves[curve_idx];
        Point base = {cv->px, cv->py, 0};
        u64 counts[MAXM] = {0}, cumulative[MAXM] = {0}, setup_atoms = 0;
        double harmonic = 0;
        for (int i = 0; i < m; i++) harmonic += 1.0 / (i + 1);
        u64 scale = (u64)(((double)(cv->r - 1)) / (2.0 * harmonic));
        u64 sum = 0;
        for (int i = 0; i < m; i++) {
            counts[i] = scale / (i + 1);
            sum += counts[i]; cumulative[i] = sum;
        }
        Point atom_points[MAXM];
        for (int i = 0; i < m; i++) atom_points[i] = pmul(i + 1, base, cv->p, cv->a, &setup_atoms);
        for (int trial = 0; trial < trials; trial++) {
            u64 seed = cv->seed ^ (0x4D554c544941544fULL * (u64)(m + 1)) ^
                       (0x9E3779B97F4A7C15ULL * (u64)(trial + 1));
            u64 rng = seed, ticket = splitmix(&rng) % cv->r;
            int atom = -1;
            u64 n = 0;
            for (int i = 0; i < m; i++) {
                if (ticket < cumulative[i]) { atom = i; n = i + 1; break; }
            }
            if (atom < 0) n = m + 1 + splitmix(&rng) % (cv->r - m - 1);
            u64 dummy = 0;
            Point Q = pmul(n, base, cv->p, cv->a, &dummy);
            u64 k_hybrid = UINT64_MAX, checks = m, adds_hybrid = 0, setup_hybrid = 0;
            if (atom >= 0 && peq(Q, atom_points[atom])) {
                k_hybrid = n; checks = atom + 1;
            } else {
                adds_hybrid = rho(cv, Q, seed ^ 0x52484f5f57414c4bULL, &setup_hybrid);
                if (adds_hybrid != UINT64_MAX) k_hybrid = n;
            }
            u64 setup_uniform = 0;
            u64 adds_uniform = rho(cv, Q, seed ^ 0x52484f5f57414c4bULL, &setup_uniform);
            u64 k_uniform = adds_uniform == UINT64_MAX ? UINT64_MAX : n;
            int ok_h = k_hybrid == n, ok_u = k_uniform == n;
            #pragma omp critical
            {
                fprintf(out, "%d,%d,%d,%d,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%d,%d,\"",
                        curve_idx, m, trial, atom,
                        (unsigned long long)n, (unsigned long long)k_hybrid,
                        (unsigned long long)k_uniform, (unsigned long long)checks,
                        (unsigned long long)adds_hybrid, (unsigned long long)adds_uniform,
                        (unsigned long long)setup_hybrid, (unsigned long long)setup_uniform, ok_h, ok_u);
                for (int i = 0; i < m; i++) fprintf(out, "%s%llu", i ? ";" : "", (unsigned long long)counts[i]);
                fprintf(out, "\"\n");
                fflush(out);
            }
        }
    }
    if (outpath) fclose(out);
    return 0;
}
