/*
 * T-2724 paired Pollard-rho engine.
 * Jump i is R_i = c_i * P + Q, so b_i = 1 and scalar differences follow c_i.
 * Every successful recovery is checked by k*P = Q. Every group addition is counted.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { int64_t x, y, inf; } Pt;

static int64_t mod(int64_t a, int64_t m) {
    a %= m;
    return a < 0 ? a + m : a;
}

static int64_t modpow(int64_t a, int64_t e, int64_t m) {
    int64_t r = 1 % m;
    a = mod(a, m);
    while (e) {
        if (e & 1) r = (r * a) % m;
        a = (a * a) % m;
        e >>= 1;
    }
    return r;
}

static int64_t inv(int64_t a, int64_t m) {
    return modpow(mod(a, m), m - 2, m);
}

static Pt padd(Pt A, Pt B, int64_t p, int64_t a, long *adds) {
    (*adds)++;
    if (A.inf) return B;
    if (B.inf) return A;
    if (A.x == B.x) {
        if (mod(A.y + B.y, p) == 0) { Pt I = {0, 0, 1}; return I; }
        int64_t num = mod(3 * A.x % p * A.x + a, p);
        int64_t den = mod(2 * A.y, p);
        int64_t lam = num * inv(den, p) % p;
        int64_t x = mod(lam * lam - 2 * A.x, p);
        int64_t y = mod(lam * (A.x - x) - A.y, p);
        Pt R = {x, y, 0};
        return R;
    }
    int64_t lam = mod(B.y - A.y, p) * inv(mod(B.x - A.x, p), p) % p;
    int64_t x = mod(lam * lam - A.x - B.x, p);
    int64_t y = mod(lam * (A.x - x) - A.y, p);
    Pt R = {x, y, 0};
    return R;
}

static Pt pmul(int64_t k, Pt P, int64_t p, int64_t a, long *adds) {
    Pt R = {0, 0, 1};
    Pt B = P;
    while (k) {
        if (k & 1) R = padd(R, B, p, a, adds);
        k >>= 1;
        if (k) B = padd(B, B, p, a, adds);
    }
    return R;
}

static int pt_eq(Pt A, Pt B) {
    if (A.inf || B.inf) return A.inf && B.inf;
    return A.x == B.x && A.y == B.y;
}

static uint64_t splitmix64(uint64_t *state) {
    uint64_t z = (*state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static int is_sidon(const int64_t *S, int m, int64_t r) {
    for (int i = 0; i < m; i++) {
        for (int j = i + 1; j < m; j++) {
            int64_t d1 = mod(S[i] - S[j], r);
            for (int u = 0; u < m; u++) {
                for (int v = 0; v < m; v++) {
                    if (u == v) continue;
                    if (u == i && v == j) continue;
                    if (mod(S[u] - S[v], r) == d1) return 0;
                }
            }
        }
    }
    return 1;
}

static int build_sidon(int64_t r, int m, uint64_t seed, int64_t *S) {
    uint64_t st = seed;
    for (int attempt = 0; attempt < 20000; attempt++) {
        unsigned char *in = (unsigned char *)calloc((size_t)r, 1);
        S[0] = 0; in[0] = 1;
        int n = 1;
        while (n < m) {
            int64_t x = 1 + (int64_t)(splitmix64(&st) % (uint64_t)(r - 1));
            if (!in[x]) { in[x] = 1; S[n++] = x; }
        }
        free(in);
        if (is_sidon(S, m, r)) return 1;
    }
    return 0;
}

static void random_set(int64_t r, int m, uint64_t seed, int64_t *S) {
    uint64_t st = seed;
    unsigned char *in = (unsigned char *)calloc((size_t)r, 1);
    S[0] = 0; in[0] = 1;
    int n = 1;
    while (n < m) {
        int64_t x = 1 + (int64_t)(splitmix64(&st) % (uint64_t)(r - 1));
        if (!in[x]) { in[x] = 1; S[n++] = x; }
    }
    free(in);
}

static int solve(Pt P, Pt Q, int64_t p, int64_t a, int64_t r, const int64_t *C, int m,
                 uint64_t seed, long *adds_out, int64_t *k_out) {
    long adds = 0;
    Pt R[32];
    for (int i = 0; i < m; i++) {
        Pt cP = pmul(C[i], P, p, a, &adds);
        R[i] = padd(cP, Q, p, a, &adds);
    }
    /* two independent starts from the same seed stream, Floyd on each is unnecessary;
       use a single walk with distinguished collision via Brent, counting additions. */
    uint64_t st = seed;
    int64_t a0 = (int64_t)(splitmix64(&st) % (uint64_t)r);
    int64_t b0 = (int64_t)(splitmix64(&st) % (uint64_t)r);
    Pt X = padd(pmul(a0, P, p, a, &adds), pmul(b0, Q, p, a, &adds), p, a, &adds);
    int64_t aa = a0, bb = b0;
    Pt Y = X;
    int64_t ay = aa, by = bb;
    long limit = 40 * (long)(1 + (int)(r / 2)); /* generous; sqrt(r) is far smaller */
    /* Brent cycle detection */
    long power = 1, lam = 0;
    Y = X; ay = aa; by = bb;
    for (long iter = 0; iter < limit; iter++) {
        if (lam == power) {
            X = Y; aa = ay; bb = by;
            power *= 2;
            lam = 0;
        }
        int idx = Y.inf ? 0 : (int)(Y.x % m);
        Y = padd(Y, R[idx], p, a, &adds);
        ay = mod(ay + C[idx], r);
        by = mod(by + 1, r);
        lam++;
        if (pt_eq(X, Y)) {
            int64_t db = mod(bb - by, r);
            if (db == 0) { *adds_out = adds; return 0; }
            int64_t k = mod(ay - aa, r) * inv(db, r) % r;
            /* inv above used wrong modulus if I passed p; fix below */
            (void)k;
            int64_t kk = mod((ay - aa) * inv(db, r), r);
            Pt check = pmul(kk, P, p, a, &adds);
            *adds_out = adds;
            if (!pt_eq(check, Q)) return 0;
            *k_out = kk;
            return 1;
        }
    }
    *adds_out = adds;
    return 0;
}

/* The inv call in solve used a mistaken first attempt; keep a clean version. */
static int solve_clean(Pt P, Pt Q, int64_t p, int64_t a, int64_t r, const int64_t *C, int m,
                       uint64_t seed, long *adds_out, int64_t *k_out) {
    long adds = 0;
    Pt R[32];
    for (int i = 0; i < m; i++) {
        Pt cP = pmul(C[i], P, p, a, &adds);
        R[i] = padd(cP, Q, p, a, &adds);
    }
    uint64_t st = seed;
    int64_t a0 = 1 + (int64_t)(splitmix64(&st) % (uint64_t)(r - 1));
    int64_t b0 = 1 + (int64_t)(splitmix64(&st) % (uint64_t)(r - 1));
    long adds_start = adds;
    Pt X = padd(pmul(a0, P, p, a, &adds), pmul(b0, Q, p, a, &adds), p, a, &adds);
    (void)adds_start;
    int64_t aa = a0, bb = b0;
    Pt Y = X;
    int64_t ay = aa, by = bb;
    long power = 1, lam = 0;
    long limit = 80L * (long)(1 << ((64 - __builtin_clzll((unsigned long long)r)) / 2 + 2));
    for (long iter = 0; iter < limit; iter++) {
        if (lam == power) {
            X = Y; aa = ay; bb = by;
            power *= 2;
            lam = 0;
        }
        int idx = Y.inf ? 0 : (int)(Y.x % m);
        Y = padd(Y, R[idx], p, a, &adds);
        ay = mod(ay + C[idx], r);
        by = mod(by + 1, r);
        lam++;
        if (pt_eq(X, Y) && !(aa == ay && bb == by)) {
            int64_t db = mod(bb - by, r);
            if (db == 0) continue;
            int64_t kk = mod(mod(ay - aa, r) * inv(db, r), r);
            Pt check = pmul(kk, P, p, a, &adds);
            *adds_out = adds;
            if (!pt_eq(check, Q)) return 0;
            *k_out = kk;
            return 1;
        }
    }
    *adds_out = adds;
    return 0;
}

int main(void) {
    /* stdin: bits p a b r px py   then 50 secrets? secrets generated here from seed */
    int bits;
    int64_t p, a, b, r, px, py;
    int curve = 0;
    printf("curve trial arm adds k ok\n");
    while (scanf("%d %lld %lld %lld %lld %lld %lld", &bits, (long long *)&p, (long long *)&a,
                 (long long *)&b, (long long *)&r, (long long *)&px, (long long *)&py) == 7) {
        Pt P = {px, py, 0};
        int64_t sidon[16], rnd[16];
        uint64_t sseed = 0x51D01600ULL ^ ((uint64_t)r << 8) ^ (uint64_t)curve;
        uint64_t rseed = 0xA11CE016ULL ^ ((uint64_t)r << 8) ^ (uint64_t)curve;
        if (!build_sidon(r, 16, sseed, sidon)) {
            fprintf(stderr, "sidon fail curve %d r %lld\n", curve, (long long)r);
            return 1;
        }
        random_set(r, 16, rseed, rnd);
        int rnd_sidon = is_sidon(rnd, 16, r);
        fprintf(stderr, "curve %d bits %d r %lld rnd_sidon %d\n", curve, bits, (long long)r, rnd_sidon);
        for (int t = 0; t < 50; t++) {
            uint64_t kseed = 0xC0FFEEULL ^ ((uint64_t)curve << 16) ^ (uint64_t)t;
            int64_t secret = 1 + (int64_t)(splitmix64(&kseed) % (uint64_t)(r - 1));
            long dummy = 0;
            Pt Q = pmul(secret, P, p, a, &dummy);
            for (int arm = 0; arm < 2; arm++) {
                const int64_t *C = arm == 0 ? sidon : rnd;
                long adds = 0;
                int64_t k = -1;
                uint64_t wseed = 0xBEEFULL ^ ((uint64_t)curve << 20) ^ ((uint64_t)t << 4) ^ (uint64_t)arm;
                int ok = solve_clean(P, Q, p, a, r, C, 16, wseed, &adds, &k);
                printf("%d %d %d %ld %lld %d\n", curve, t, arm, adds, (long long)k, ok && k == secret);
                if (!(ok && k == secret)) {
                    fprintf(stderr, "fail curve %d trial %d arm %d ok %d k %lld secret %lld\n",
                            curve, t, arm, ok, (long long)k, (long long)secret);
                }
            }
        }
        curve++;
    }
    return 0;
}
