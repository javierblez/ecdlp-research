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

static u64 gcd_u64(u64 a, u64 b) { while (b) { u64 t = a % b; a = b; b = t; } return a; }
static u64 inverse_unit(u64 a, u64 n) {
    __int128 t = 0, nt = 1, r = n, nr = a;
    while (nr) {
        __int128 q = r / nr, tmp = t - q * nt;
        t = nt; nt = tmp; tmp = r - q * nr; r = nr; nr = tmp;
    }
    if (r != 1) return 0;
    t %= n; if (t < 0) t += n;
    return (u64)t;
}
static int recover_scalar(u64 numerator, u64 denominator, const Curve *cv,
                          Point base, Point Q, u64 *answer) {
    u64 n = cv->r, g = gcd_u64(denominator, n);
    if (g == 0 || numerator % g) return 0;
    u64 n1 = n / g, d1 = denominator / g, a1 = numerator / g;
    u64 inverse = inverse_unit(d1, n1);
    if (!inverse) return 0;
    u64 x0 = mulmod(a1, inverse, n1);
    for (u64 k = 0; k < g; k++) {
        u64 candidate = x0 + k * n1, check_work = 0;
        Point check = pmul(candidate, base, cv->p, cv->a, &check_work);
        if (peq(check, Q)) { *answer = candidate; return 1; }
    }
    return 0;
}

static u64 rho(const Curve *cv, Point Q, u64 seed, u64 *setup_out, u64 *answer) {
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
                if (denominator && recover_scalar(numerator, denominator, cv, base, Q, answer)) {
                    solved = 1; break;
                }
                break;
            }
        }
    }
    *setup_out += setup;
    return solved ? adds : UINT64_MAX;
}

typedef struct { char id[32]; int bits, index; u64 h, r, N, p, a, b, rx, ry, seed; } Cofactor;

int main(int argc, char **argv) {
    if (argc != 5) {
        fprintf(stderr, "usage: %s curves.tsv trials threads output.csv\n", argv[0]);
        return 2;
    }
    int trials = atoi(argv[2]), threads = atoi(argv[3]);
    FILE *input = fopen(argv[1], "r");
    if (!input) return 2;
    char header[512];
    if (!fgets(header, sizeof(header), input)) return 2;
    Cofactor curves[16];
    int nc = 0;
    while (nc < 16 && fscanf(input, "%31s %d %d %llu %llu %llu %llu %llu %llu %llu %llu %llu",
           curves[nc].id, &curves[nc].bits, &curves[nc].index,
           (unsigned long long *)&curves[nc].h, (unsigned long long *)&curves[nc].r,
           (unsigned long long *)&curves[nc].N, (unsigned long long *)&curves[nc].p,
           (unsigned long long *)&curves[nc].a, (unsigned long long *)&curves[nc].b,
           (unsigned long long *)&curves[nc].rx, (unsigned long long *)&curves[nc].ry,
           (unsigned long long *)&curves[nc].seed) == 12) nc++;
    fclose(input);
    if (nc != 16) return 2;
    FILE *out = fopen(argv[4], "w");
    if (!out) return 2;
    fprintf(out, "curve,trial,n,x_h,x_r,k_ph,k_full,adds_ph,adds_full,setup_ph,setup_full,ok_ph,ok_full\n");
    #pragma omp parallel for num_threads(threads) schedule(dynamic, 1)
    for (int ci = 0; ci < nc; ci++) {
        const Cofactor *c = &curves[ci];
        Curve full = {.p=c->p, .a=c->a, .b=c->b, .r=c->N, .px=c->rx, .py=c->ry};
        Point R = {c->rx, c->ry, 0};
        for (int trial = 0; trial < trials; trial++) {
            u64 seed = c->seed ^ (0x9E3779B97F4A7C15ULL * (u64)(trial + 1));
            u64 rng = seed, n = 1 + splitmix(&rng) % (c->N - 1), dummy = 0;
            Point Q = pmul(n, R, c->p, c->a, &dummy);
            u64 setup_full = 0, k_full = 0;
            u64 adds_full = rho(&full, Q, seed ^ 0x434f464143544f52ULL, &setup_full, &k_full);

            u64 projection_work = 0;
            Point RH = pmul(c->r, R, c->p, c->a, &projection_work);
            Point QH = pmul(c->r, Q, c->p, c->a, &projection_work);
            u64 x_h = c->h, setup_h = 0;
            for (u64 j = 0; j < c->h; j++) {
                Point check = pmul(j, RH, c->p, c->a, &setup_h);
                if (peq(check, QH)) { x_h = j; break; }
            }
            Point P = pmul(c->h, R, c->p, c->a, &projection_work);
            Point Qsub = pmul(c->h, Q, c->p, c->a, &projection_work);
            Curve sub = {.p=c->p, .a=c->a, .b=c->b, .r=c->r, .px=P.x, .py=P.y};
            u64 setup_sub = 0, x_r = 0;
            u64 adds_rho = rho(&sub, Qsub, seed ^ 0x434f464143544f52ULL, &setup_sub, &x_r);
            u64 k_ph = UINT64_MAX;
            if (x_h < c->h && adds_rho != UINT64_MAX) {
                for (u64 t = 0; t < c->h; t++) {
                    u64 candidate = x_r + c->r * t;
                    if (candidate % c->h == x_h) { k_ph = candidate; break; }
                }
            }
            u64 setup_ph = projection_work + setup_h + setup_sub;
            u64 adds_ph = adds_rho == UINT64_MAX ? UINT64_MAX : adds_rho + x_h + 1;
            int ok_ph = 0, ok_full = adds_full != UINT64_MAX && k_full == n;
            if (k_ph != UINT64_MAX) {
                u64 check_work = 0;
                Point check = pmul(k_ph, R, c->p, c->a, &check_work);
                ok_ph = peq(check, Q) && k_ph == n;
            }
            #pragma omp critical
            {
                fprintf(out, "%d,%d,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%d,%d\n",
                        ci, trial, (unsigned long long)n, (unsigned long long)x_h,
                        (unsigned long long)x_r, (unsigned long long)k_ph,
                        (unsigned long long)k_full, (unsigned long long)adds_ph,
                        (unsigned long long)adds_full, (unsigned long long)setup_ph,
                        (unsigned long long)setup_full, ok_ph, ok_full);
                fflush(out);
            }
        }
    }
    fclose(out);
    return 0;
}
