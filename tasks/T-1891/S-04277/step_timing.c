/*
 * T-1891 timing harness for one G6 class-walk step.
 * Plain step: modular addition of a nonzero step.
 * Fold step: plain step, then canonical minimum of the order-6 orbit.
 * mode 0 = pseudo-Mersenne reduction, 1 = Montgomery multiply, 2 = Barrett multiply.
 */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

typedef unsigned __int128 u128;

static volatile uint64_t sink;

static double now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC_RAW, &ts);
    return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

static uint64_t reduce_pm(u128 x, uint64_t p, int k, uint64_t c) {
    uint64_t mask = (1ULL << k) - 1ULL;
    while (x >= p) {
        uint64_t hi = (uint64_t)(x >> k);
        uint64_t lo = (uint64_t)x & mask;
        if (hi == 0) {
            x -= p;
        } else {
            x = (u128)lo + (u128)hi * c;
        }
    }
    return (uint64_t)x;
}

/* Barrett reduction for k <= 52. x < p^2 fits in 128 bits, but x * mu can
 * need up to 157 bits, so the product is formed in three 64-bit limbs. */
static uint64_t reduce_barrett(u128 x, uint64_t p, uint64_t mu, int shift) {
    uint64_t x0 = (uint64_t)x;
    uint64_t x1 = (uint64_t)(x >> 64);
    u128 p0 = (u128)x0 * mu;
    u128 p1 = (u128)x1 * mu;
    u128 mid = (p0 >> 64) + (uint64_t)p1;
    uint64_t w0 = (uint64_t)p0;
    uint64_t w1 = (uint64_t)mid;
    uint64_t w2 = (uint64_t)((p1 >> 64) + (mid >> 64));
    u128 q;
    if (shift < 64) {
        q = ((u128)w1 << (64 - shift)) | (w0 >> shift);
    } else if (shift == 64) {
        q = w1;
    } else {
        q = ((u128)w2 << (128 - shift)) | (w1 >> (shift - 64));
    }
    u128 r = x - q * p;
    while (r >= p) r -= p;
    return (uint64_t)r;
}

static uint64_t mont_mul(uint64_t aR, uint64_t bR, uint64_t p, uint64_t pinv, int k) {
    uint64_t mask = (1ULL << k) - 1ULL;
    u128 t = (u128)aR * bR;
    uint64_t m = (uint64_t)t * pinv & mask;
    u128 u = (t + (u128)m * p) >> k;
    if (u >= p) u -= p;
    return (uint64_t)u;
}

static uint64_t modmul(uint64_t a, uint64_t b, int mode, uint64_t p, int k, uint64_t c,
                       uint64_t pinv, u128 mu, int shift, uint64_t r2) {
    if (mode == 0) return reduce_pm((u128)a * b, p, k, c);
    if (mode == 2) return reduce_barrett((u128)a * b, p, (uint64_t)mu, shift);
    uint64_t aR = mont_mul(a, r2, p, pinv, k);
    uint64_t bR = mont_mul(b, r2, p, pinv, k);
    uint64_t cR = mont_mul(aR, bR, p, pinv, k);
    return mont_mul(cR, 1, p, pinv, k);
}

static uint64_t fold(uint64_t x, uint64_t lam, uint64_t lam2, int mode, uint64_t p, int k, uint64_t c,
                     uint64_t pinv, u128 mu, int shift, uint64_t r2) {
    uint64_t x1, x2;
    if (mode == 1) {
        /* One conversion in, two Montgomery products, two conversions out.
         * The minimum is taken on ordinary residues. lambda Montgomery forms
         * are loop-invariant and are rebuilt here only for the smoke path. */
        uint64_t lamR = mont_mul(lam, r2, p, pinv, k);
        uint64_t lam2R = mont_mul(lam2, r2, p, pinv, k);
        uint64_t xR = mont_mul(x, r2, p, pinv, k);
        x1 = mont_mul(mont_mul(xR, lamR, p, pinv, k), 1, p, pinv, k);
        x2 = mont_mul(mont_mul(xR, lam2R, p, pinv, k), 1, p, pinv, k);
    } else {
        x1 = modmul(x, lam, mode, p, k, c, pinv, mu, shift, r2);
        x2 = modmul(x, lam2, mode, p, k, c, pinv, mu, shift, r2);
    }
    uint64_t m = x;
    if (x1 < m) m = x1;
    if (x2 < m) m = x2;
    return m;
}

static double bench(int mode, int do_fold, uint64_t p, int k, uint64_t c, uint64_t lam, uint64_t lam2,
                    uint64_t seed, long n) {
    uint64_t pinv = 0, r2 = 0;
    /* pinv = -p^{-1} mod 2^k, computed by Newton */
    uint64_t inv = 1;
    for (int i = 0; i < 6; i++) inv *= 2 - p * inv;
    uint64_t mask = (1ULL << k) - 1ULL;
    pinv = (uint64_t)(-(int64_t)inv) & mask;
    r2 = (uint64_t)((((u128)1 << k) % p) * (((u128)1 << k) % p) % p);
    int shift = 2 * k;
    u128 mu = ((u128)1 << shift) / p;
    uint64_t x = 1 + (seed % (p - 1));
    uint64_t s = 1 + ((seed >> 7) % (p - 1));
    /* warmup */
    for (int i = 0; i < 1000; i++) {
        x += s; if (x >= p) x -= p;
        if (do_fold) x = fold(x, lam, lam2, mode, p, k, c, pinv, mu, shift, r2);
    }
    uint64_t lamR = 0, lam2R = 0;
    if (mode == 1 && do_fold) {
        lamR = mont_mul(lam, r2, p, pinv, k);
        lam2R = mont_mul(lam2, r2, p, pinv, k);
    }
    double t0 = now_ns();
    for (long i = 0; i < n; i++) {
        x += s;
        if (x >= p) x -= p;
        if (do_fold && mode == 1) {
            uint64_t xR = mont_mul(x, r2, p, pinv, k);
            uint64_t x1 = mont_mul(mont_mul(xR, lamR, p, pinv, k), 1, p, pinv, k);
            uint64_t x2 = mont_mul(mont_mul(xR, lam2R, p, pinv, k), 1, p, pinv, k);
            if (x1 < x) x = x1;
            if (x2 < x) x = x2;
        } else if (do_fold) {
            x = fold(x, lam, lam2, mode, p, k, c, pinv, mu, shift, r2);
        }
        s++;
        if (s >= p) s = 1;
    }
    double t1 = now_ns();
    sink = x;
    return (t1 - t0) / (double)n;
}

int main(int argc, char **argv) {
    if (argc != 10) {
        fprintf(stderr, "usage: mode fold p k c lam lam2 seed n\n");
        return 2;
    }
    int mode = atoi(argv[1]);
    int do_fold = atoi(argv[2]);
    uint64_t p = strtoull(argv[3], NULL, 10);
    int k = atoi(argv[4]);
    uint64_t c = strtoull(argv[5], NULL, 10);
    uint64_t lam = strtoull(argv[6], NULL, 10);
    uint64_t lam2 = strtoull(argv[7], NULL, 10);
    uint64_t seed = strtoull(argv[8], NULL, 10);
    long n = strtol(argv[9], NULL, 10);
    /* correctness smoke: fold orbit values must match generic reduction */
    uint64_t pinv = 0, r2 = 0, inv = 1;
    for (int i = 0; i < 6; i++) inv *= 2 - p * inv;
    uint64_t mask = (1ULL << k) - 1ULL;
    pinv = (uint64_t)(-(int64_t)inv) & mask;
    r2 = (uint64_t)((((u128)1 << k) % p) * (((u128)1 << k) % p) % p);
    u128 mu = ((u128)1 << (2 * k)) / p;
    uint64_t smoke = seed ? seed : 1;
    for (int i = 0; i < 10000; i++) {
        smoke = smoke * 6364136223846793005ULL + 1;
        uint64_t a = 1 + (smoke % (p - 1));
        smoke = smoke * 6364136223846793005ULL + 1;
        uint64_t b = 1 + (smoke % (p - 1));
        uint64_t ref = (uint64_t)(((u128)a * b) % p);
        uint64_t got = modmul(a, b, mode, p, k, c, pinv, mu, 2 * k, r2);
        if (got != ref) {
            fprintf(stderr, "mul mismatch mode %d a %llu b %llu got %llu ref %llu\n",
                    mode, (unsigned long long)a, (unsigned long long)b,
                    (unsigned long long)got, (unsigned long long)ref);
            return 1;
        }
        uint64_t folded = fold(a, lam, lam2, mode, p, k, c, pinv, mu, 2 * k, r2);
        uint64_t r1 = (uint64_t)(((u128)a * lam) % p);
        uint64_t r2v = (uint64_t)(((u128)a * lam2) % p);
        uint64_t expect = a;
        if (r1 < expect) expect = r1;
        if (r2v < expect) expect = r2v;
        if (folded != expect) {
            fprintf(stderr, "fold mismatch mode %d\n", mode);
            return 1;
        }
    }
    double best = 1e300, sum = 0;
    int reps = 5;
    for (int r = 0; r < reps; r++) {
        double ns = bench(mode, do_fold, p, k, c, lam, lam2, seed + (uint64_t)r, n);
        if (ns < best) best = ns;
        sum += ns;
        printf("rep %d ns %.6f\n", r, ns);
    }
    printf("median_proxy_best %.6f mean %.6f sink %llu\n", best, sum / reps, (unsigned long long)sink);
    return 0;
}
