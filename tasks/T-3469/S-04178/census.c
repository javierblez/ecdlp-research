#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <omp.h>

#define MASTER_SEED 23902026ULL
#define GAMMA 0x9e3779b97f4a7c15ULL
#define MUL1 0xbf58476d1ce4e5b9ULL
#define MUL2 0x94d049bb133111ebULL
#define MAXN 16384
#define PREFIX1 1024
#define PREFIX2 4096

static uint64_t mix64(uint64_t z) {
    z += GAMMA;
    z = (z ^ (z >> 30)) * MUL1;
    z = (z ^ (z >> 27)) * MUL2;
    return z ^ (z >> 31);
}

static uint64_t rng_next(uint64_t *state) {
    *state += GAMMA;
    uint64_t z = *state;
    z = (z ^ (z >> 30)) * MUL1;
    z = (z ^ (z >> 27)) * MUL2;
    return z ^ (z >> 31);
}

static uint32_t mulmod(uint64_t a, uint64_t b, uint32_t p) {
    return (uint32_t)((a * b) % p);
}

static uint32_t powmod(uint64_t a, uint64_t e, uint32_t p) {
    uint64_t r = 1;
    a %= p;
    while (e) {
        if (e & 1) r = (r * a) % p;
        a = (a * a) % p;
        e >>= 1;
    }
    return (uint32_t)r;
}

static int is_prime_u32(uint32_t n) {
    if (n < 2) return 0;
    if (n % 2 == 0) return n == 2;
    if (n % 3 == 0) return n == 3;
    for (uint32_t d = 5; (uint64_t)d * d <= n; d += 6) {
        if (n % d == 0 || n % (d + 2) == 0) return 0;
    }
    return 1;
}

static int64_t sqrt_mod(uint32_t a, uint32_t p) {
    a %= p;
    if (a == 0) return 0;
    if (powmod(a, (p - 1) / 2, p) != 1) return -1;
    if (p % 4 == 3) return powmod(a, (p + 1) / 4, p);
    uint32_t q = p - 1;
    int s = 0;
    while ((q & 1) == 0) { q >>= 1; s++; }
    uint32_t z = 2;
    while (powmod(z, (p - 1) / 2, p) != p - 1) z++;
    uint32_t c = powmod(z, q, p);
    uint32_t x = powmod(a, (q + 1) / 2, p);
    uint32_t t = powmod(a, q, p);
    int m = s;
    while (t != 1) {
        int i = 1;
        uint32_t tt = mulmod(t, t, p);
        while (tt != 1) { tt = mulmod(tt, tt, p); i++; }
        uint32_t b = c;
        for (int j = 0; j < m - i - 1; j++) b = mulmod(b, b, p);
        x = mulmod(x, b, p);
        uint32_t b2 = mulmod(b, b, p);
        t = mulmod(t, b2, p);
        c = b2;
        m = i;
    }
    return x;
}

typedef struct {
    uint32_t x, y;
    int inf;
} Point;

static Point pt_inf(void) {
    Point r = {0, 0, 1};
    return r;
}

static Point pt_add(Point P, Point Q, uint32_t a, uint32_t p) {
    if (P.inf) return Q;
    if (Q.inf) return P;
    uint32_t lam;
    if (P.x == Q.x) {
        uint64_t ysum = (uint64_t)P.y + Q.y;
        if (ysum % p == 0) return pt_inf();
        // doubling: (3x^2 + a) / (2y)
        uint32_t num = (mulmod(3, mulmod(P.x, P.x, p), p) + a) % p;
        uint32_t den = (uint32_t)((2ULL * P.y) % p);
        if (den == 0) return pt_inf();
        lam = mulmod(num, powmod(den, p - 2, p), p);
    } else {
        uint32_t dx = (Q.x >= P.x) ? (Q.x - P.x) : (Q.x + p - P.x);
        uint32_t dy = (Q.y >= P.y) ? (Q.y - P.y) : (Q.y + p - P.y);
        lam = mulmod(dy, powmod(dx, p - 2, p), p);
    }
    uint32_t x3 = (uint32_t)(((uint64_t)lam * lam % p + p - P.x + p - Q.x) % p);
    uint32_t y3 = (uint32_t)(((uint64_t)lam * ((P.x + p - x3) % p) % p + p - P.y) % p);
    Point R = {x3, y3, 0};
    return R;
}

static Point pt_mul(uint32_t k, Point P, uint32_t a, uint32_t p) {
    Point R = pt_inf();
    while (k) {
        if (k & 1) R = pt_add(R, P, a, p);
        P = pt_add(P, P, a, p);
        k >>= 1;
    }
    return R;
}

static uint64_t point_key(Point P) {
    if (P.inf) return 0xffffffffffffffffULL;
    return ((uint64_t)P.x << 32) | (uint64_t)P.y;
}

static uint64_t hash_key(uint64_t k) {
    k ^= k >> 33;
    k *= 0xff51afd7ed558ccdULL;
    k ^= k >> 33;
    return k;
}

static uint32_t point_order(Point P, uint32_t a, uint32_t p) {
    uint32_t sq = (uint32_t)sqrt((double)p);
    while ((uint64_t)(sq + 1) * (sq + 1) <= p) sq++;
    while ((uint64_t)sq * sq > p) sq--;
    uint64_t nmax = (uint64_t)p + 1 + 2ULL * sq + 16;
    uint32_t M = 1;
    while ((uint64_t)M * M < nmax) M++;
    uint32_t hsize = 1;
    while (hsize < 4 * M) hsize <<= 1;
    uint64_t *keys = malloc((size_t)hsize * sizeof(uint64_t));
    uint32_t *vals = malloc((size_t)hsize * sizeof(uint32_t));
    for (uint32_t i = 0; i < hsize; i++) vals[i] = 0xffffffffU;
    Point cur = pt_inf();
    for (uint32_t j = 0; j < M; j++) {
        uint64_t key = point_key(cur);
        uint32_t pos = (uint32_t)(hash_key(key) & (hsize - 1));
        while (vals[pos] != 0xffffffffU) pos = (pos + 1) & (hsize - 1);
        keys[pos] = key;
        vals[pos] = j;
        cur = pt_add(cur, P, a, p);
    }
    Point Q = pt_mul(M, P, a, p);
    Point G = pt_inf();
    for (uint32_t i = 1; i <= M; i++) {
        G = pt_add(G, Q, a, p);
        uint64_t key = point_key(G);
        uint32_t pos = (uint32_t)(hash_key(key) & (hsize - 1));
        while (vals[pos] != 0xffffffffU) {
            if (keys[pos] == key) {
                uint32_t j = vals[pos];
                uint64_t cand = (uint64_t)i * M - j;
                if (cand > 0) {
                    free(keys); free(vals);
                    return (uint32_t)cand;
                }
            }
            pos = (pos + 1) & (hsize - 1);
        }
    }
    free(keys); free(vals);
    return 0;
}

static int bm_record(const uint32_t *s, int N, uint32_t p, int *out1, int *out2, int *outN) {
    uint32_t *C = calloc((size_t)N + 1, sizeof(uint32_t));
    uint32_t *B = calloc((size_t)N + 1, sizeof(uint32_t));
    uint32_t *T = calloc((size_t)N + 1, sizeof(uint32_t));
    if (!C || !B || !T) { fprintf(stderr, "alloc fail\n"); exit(1); }
    C[0] = 1;
    B[0] = 1;
    int L = 0, m = 1, degB = 0;
    uint32_t b = 1, b_inv = 1;
    for (int n = 0; n < N; n++) {
        uint64_t d = s[n];
        for (int i = 1; i <= L; i++) d += (uint64_t)C[i] * s[n - i];
        d %= p;
        if (d == 0) {
            m++;
        } else {
            uint32_t coef = (uint32_t)((d * b_inv) % p);
            int oldL = L;
            if (2 * L <= n) {
                memcpy(T, C, (size_t)(oldL + 1) * sizeof(uint32_t));
                for (int i = 0; i <= degB && i + m <= N; i++) {
                    if (B[i]) {
                        uint32_t t = (uint32_t)((uint64_t)coef * B[i] % p);
                        C[i + m] = (C[i + m] >= t) ? (C[i + m] - t) : (C[i + m] + p - t);
                    }
                }
                uint32_t *tmp = B; B = T; T = tmp;
                degB = oldL;
                b = (uint32_t)d;
                b_inv = powmod(b, p - 2, p);
                L = n + 1 - oldL;
                m = 1;
            } else {
                for (int i = 0; i <= degB && i + m <= N; i++) {
                    if (B[i]) {
                        uint32_t t = (uint32_t)((uint64_t)coef * B[i] % p);
                        C[i + m] = (C[i + m] >= t) ? (C[i + m] - t) : (C[i + m] + p - t);
                    }
                }
                m++;
            }
        }
        int len = n + 1;
        if (len == PREFIX1) *out1 = L;
        if (len == PREFIX2) *out2 = L;
        if (len == N) *outN = L;
    }
    free(C); free(B); free(T);
    return L;
}

typedef struct {
    int index;
    int B;
    uint32_t p, a, b, Px, Py, r;
} Curve;

int main(void) {
    int bits[3] = {16, 20, 24};
    Curve curves[24];
    int ncurves = 0;
    for (int bi = 0; bi < 3; bi++) {
        int B = bits[bi];
        uint32_t lo = 1u << (B - 1);
        uint32_t mask = (1u << B) - 1u;
        uint64_t st = MASTER_SEED ^ ((uint64_t)B << 32) ^ 0xC0FFEEULL;
        int found = 0;
        while (found < 8) {
            uint32_t p;
            do {
                p = lo | (uint32_t)(rng_next(&st) & mask);
                p |= 1u;
            } while (!is_prime_u32(p));
            uint32_t a = (uint32_t)(rng_next(&st) % p);
            uint32_t b = (uint32_t)(rng_next(&st) % p);
            if (a == 0 || b == 0) continue;
            uint32_t a3 = mulmod(mulmod(a, a, p), a, p);
            uint32_t b2 = mulmod(b, b, p);
            uint32_t disc = (uint32_t)((4ULL * a3 + 27ULL * b2) % p);
            if (disc == 0) continue;
            uint32_t x0 = (uint32_t)(rng_next(&st) % p);
            uint32_t rhs = (uint32_t)((mulmod(mulmod(x0, x0, p), x0, p) + mulmod(a, x0, p) + b) % p);
            int64_t y0 = sqrt_mod(rhs, p);
            if (y0 < 0) continue;
            if (y0 == 0) continue;
            Point P = {x0, (uint32_t)y0, 0};
            uint32_t r = point_order(P, a, p);
            if (r == 0) continue;
            if (r < lo || r >= (lo << 1)) continue;
            if (!is_prime_u32(r)) continue;
            Point check = pt_mul(r, P, a, p);
            if (!check.inf) continue;
            Curve c;
            c.index = ncurves;
            c.B = B;
            c.p = p; c.a = a; c.b = b; c.Px = x0; c.Py = (uint32_t)y0; c.r = r;
            curves[ncurves++] = c;
            found++;
            fprintf(stderr, "B=%d curve=%d p=%u a=%u b=%u P=(%u,%u) r=%u\n",
                    B, c.index, p, a, b, x0, (uint32_t)y0, r);
        }
    }
    int total = ncurves;
    uint32_t *xseq = malloc((size_t)total * MAXN * sizeof(uint32_t));
    uint32_t *yseq = malloc((size_t)total * MAXN * sizeof(uint32_t));
    uint32_t *cseq = malloc((size_t)total * MAXN * sizeof(uint32_t));
    for (int ci = 0; ci < total; ci++) {
        Curve c = curves[ci];
        Point P = {c.Px, c.Py, 0};
        Point Q = P;
        for (int k = 0; k < MAXN; k++) {
            if (Q.inf) { fprintf(stderr, "unexpected infinity\n"); exit(1); }
            xseq[(size_t)ci * MAXN + k] = Q.x;
            yseq[(size_t)ci * MAXN + k] = Q.y;
            Q = pt_add(Q, P, c.a, c.p);
        }
        uint64_t st = MASTER_SEED ^ (uint64_t)ci;
        for (int k = 0; k < MAXN; k++) {
            cseq[(size_t)ci * MAXN + k] = (uint32_t)(rng_next(&st) % c.p);
        }
    }
    int xL[24][3], yL[24][3], cL[24][3];
    #pragma omp parallel for schedule(dynamic)
    for (int task = 0; task < total * 3; task++) {
        int ci = task / 3;
        int which = task % 3;
        Curve c = curves[ci];
        const uint32_t *s = (which == 0) ? xseq : (which == 1 ? yseq : cseq);
        s += (size_t)ci * MAXN;
        int l1 = 0, l2 = 0, lN = 0;
        bm_record(s, MAXN, c.p, &l1, &l2, &lN);
        if (which == 0) { xL[ci][0] = l1; xL[ci][1] = l2; xL[ci][2] = lN; }
        else if (which == 1) { yL[ci][0] = l1; yL[ci][1] = l2; yL[ci][2] = lN; }
        else { cL[ci][0] = l1; cL[ci][1] = l2; cL[ci][2] = lN; }
    }
    int supports = 1, refutes = 0;
    int prefixes[3] = {PREFIX1, PREFIX2, MAXN};
    for (int ci = 0; ci < total; ci++) {
        for (int pi = 0; pi < 3; pi++) {
            int N0 = prefixes[pi];
            int thr = N0 / 2 - 2;
            if (xL[ci][pi] < thr || yL[ci][pi] < thr) supports = 0;
            if (N0 >= PREFIX2) {
                if (xL[ci][pi] <= N0 / 4 || yL[ci][pi] <= N0 / 4) refutes = 1;
            }
        }
    }
    const char *verdict = refutes ? "refutes" : (supports ? "supports" : "inconclusive");
    printf("{\n");
    printf("  \"seed\": %llu,\n", (unsigned long long)MASTER_SEED);
    printf("  \"N\": %d,\n", MAXN);
    printf("  \"prefixes\": [%d, %d, %d],\n", PREFIX1, PREFIX2, MAXN);
    printf("  \"verdict\": \"%s\",\n", verdict);
    printf("  \"curves\": [\n");
    for (int ci = 0; ci < total; ci++) {
        Curve c = curves[ci];
        printf("    {\"index\": %d, \"B\": %d, \"p\": %u, \"a\": %u, \"b\": %u, \"Px\": %u, \"Py\": %u, \"r\": %u, "
               "\"x_L\": [%d, %d, %d], \"y_L\": [%d, %d, %d], \"ctrl_L\": [%d, %d, %d]}%s\n",
               c.index, c.B, c.p, c.a, c.b, c.Px, c.Py, c.r,
               xL[ci][0], xL[ci][1], xL[ci][2],
               yL[ci][0], yL[ci][1], yL[ci][2],
               cL[ci][0], cL[ci][1], cL[ci][2],
               ci + 1 < total ? "," : "");
    }
    printf("  ]\n}\n");
    free(xseq); free(yseq); free(cseq);
    return 0;
}
