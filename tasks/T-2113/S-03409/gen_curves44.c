#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 u128;

static inline uint64_t splitmix64(uint64_t *state) {
    uint64_t z = (*state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static uint64_t mod_mul(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)(((u128)a * (u128)b) % m);
}

static uint64_t mod_pow(uint64_t a, uint64_t e, uint64_t m) {
    uint64_t r = 1 % m;
    a %= m;
    while (e) {
        if (e & 1) r = mod_mul(r, a, m);
        a = mod_mul(a, a, m);
        e >>= 1;
    }
    return r;
}

static int is_prime64(uint64_t n) {
    if (n < 2) return 0;
    static const uint64_t small[] = {2,3,5,7,11,13,17,19,23,29,31,37};
    for (int i = 0; i < 12; i++) {
        if (n == small[i]) return 1;
        if (n % small[i] == 0) return 0;
    }
    uint64_t d = n - 1;
    int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    for (int i = 0; i < 12; i++) {
        uint64_t x = mod_pow(small[i], d, n);
        if (x == 1 || x == n - 1) continue;
        int ok = 0;
        for (int r = 1; r < s; r++) {
            x = mod_mul(x, x, n);
            if (x == n - 1) { ok = 1; break; }
        }
        if (!ok) return 0;
    }
    return 1;
}

static uint64_t isqrt64(uint64_t x) {
    uint64_t r = 0, bit = 1ULL << 62;
    while (bit > x) bit >>= 2;
    while (bit) {
        if (x >= r + bit) { x -= r + bit; r = (r >> 1) + bit; }
        else r >>= 1;
        bit >>= 2;
    }
    return r;
}

typedef struct { uint64_t x, y; int inf; } Pt;

static Pt ec_add(Pt P, Pt Q, uint64_t a, uint64_t p) {
    if (P.inf) return Q;
    if (Q.inf) return P;
    uint64_t lam;
    if (P.x == Q.x) {
        if ((P.y + Q.y) % p == 0) { Pt O = {0, 0, 1}; return O; }
        uint64_t num = (mod_mul(3, mod_mul(P.x, P.x, p), p) + a) % p;
        uint64_t den = (2 * P.y) % p;
        lam = mod_mul(num, mod_pow(den, p - 2, p), p);
    } else {
        uint64_t num = (Q.y + p - P.y) % p;
        uint64_t den = (Q.x + p - P.x) % p;
        lam = mod_mul(num, mod_pow(den, p - 2, p), p);
    }
    uint64_t x3 = (mod_mul(lam, lam, p) + 2 * p - P.x - Q.x) % p;
    uint64_t y3 = (mod_mul(lam, (P.x + p - x3) % p, p) + p - P.y) % p;
    Pt R = {x3, y3, 0};
    return R;
}

static Pt ec_neg(Pt P, uint64_t p) {
    if (P.inf) return P;
    Pt R = {P.x, (P.y == 0) ? 0 : (p - P.y), 0};
    return R;
}

static Pt ec_mul(uint64_t k, Pt P, uint64_t a, uint64_t p) {
    Pt res = {0, 0, 1}, cur = P;
    while (k) {
        if (k & 1) res = ec_add(res, cur, a, p);
        cur = ec_add(cur, cur, a, p);
        k >>= 1;
    }
    return res;
}

/* Simple open-addressed table for BSGS baby steps (x -> signed index) */
typedef struct { uint64_t key; int32_t j; } HSE;

static int bsgs_order_candidate(uint64_t p, uint64_t a, Pt P, uint64_t *out_r) {
    uint64_t sqp = isqrt64(p);
    /* Hasse interval: [p + 1 - 2*sqp - 2, p + 1 + 2*sqp + 2], half-width <= 2*sqp + 2 */
    int64_t hw = (int64_t)(2 * sqp + 2);
    int64_t M = (int64_t)isqrt64((uint64_t)hw) + 1;
    /* Wait: use baby steps 0..M covering [-hw, hw] with giant step 2*M */
    size_t sz = 1;
    while (sz < (size_t)(M * 4 + 16)) sz <<= 1;
    size_t mask = sz - 1;
    HSE *tab = (HSE *)calloc(sz, sizeof(HSE));

    Pt cur = {0, 0, 1};
    for (int32_t j = 0; j <= M; j++) {
        if (!cur.inf) {
            uint64_t k = cur.x + 1ULL;
            size_t pos = ((k * 0x9e3779b97f4a7c15ULL) >> 32) & mask;
            while (tab[pos].key != 0) pos = (pos + 1) & mask;
            tab[pos].key = k;
            tab[pos].j = j;
        }
        cur = ec_add(cur, P, a, p);
    }
    /* Q0 = [p + 1]P */
    Pt Q0 = ec_mul(p + 1, P, a, p);
    /* G = [2*M]P */
    Pt G = ec_mul((uint64_t)(2 * M), P, a, p);
    Pt Gn = ec_neg(G, p);

    int found = 0;
    int64_t hits[4] = {0};
    int64_t Kmax = hw / (2 * M) + 2;
    /* Check i in [-Kmax, Kmax] */
    for (int sgn = 0; sgn < 2 && found < 4; sgn++) {
        Pt R = Q0;
        Pt step = (sgn == 0) ? G : Gn;
        int64_t start_i = (sgn == 0) ? 0 : 1;
        if (sgn == 1) R = ec_add(R, step, a, p);
        for (int64_t i = start_i; i <= Kmax; i++) {
            if (R.inf) {
                int64_t cand = (int64_t)(p + 1) + (sgn == 0 ? i : -i) * (2 * M);
                if (found == 0 || cand != hits[found - 1]) hits[found++] = cand;
            } else {
                uint64_t k = R.x + 1ULL;
                size_t pos = ((k * 0x9e3779b97f4a7c15ULL) >> 32) & mask;
                while (tab[pos].key != 0) {
                    if (tab[pos].key == k) {
                        int32_t j = tab[pos].j;
                        int64_t base = (int64_t)(p + 1) + (sgn == 0 ? i : -i) * (2 * M);
                        int64_t c1 = base - j, c2 = base + j;
                        if (ec_mul((uint64_t)c1, P, a, p).inf) {
                            int dup = 0;
                            for (int q = 0; q < found; q++) if (hits[q] == c1) dup = 1;
                            if (!dup && found < 4) hits[found++] = c1;
                        } else if (j != 0 && ec_mul((uint64_t)c2, P, a, p).inf) {
                            int dup = 0;
                            for (int q = 0; q < found; q++) if (hits[q] == c2) dup = 1;
                            if (!dup && found < 4) hits[found++] = c2;
                        }
                    }
                    pos = (pos + 1) & mask;
                }
            }
            R = ec_add(R, step, a, p);
        }
    }
    free(tab);
    if (found == 1 && hits[0] > 0) {
        uint64_t r = (uint64_t)hits[0];
        if ((u128)r * (u128)r > (u128)16 * (u128)p && is_prime64(r)) {
            int64_t tr = (int64_t)(p + 1) - (int64_t)r;
            if ((u128)(tr < 0 ? -tr : tr) * (u128)(tr < 0 ? -tr : tr) <= (u128)4 * (u128)p) {
                *out_r = r;
                return 1;
            }
        }
    }
    return 0;
}

int main(void) {
    uint64_t rng = 0x5432313133434745ULL; /* "T2113CGE" */
    int found = 0;
    uint64_t lo = (1ULL << 43) + (1ULL << 41);
    uint64_t hi = (1ULL << 44) - (1ULL << 41);
    uint64_t span = hi - lo;
    while (found < 8) {
        uint64_t p = lo + (splitmix64(&rng) % span);
        p |= 1ULL;
        while (!is_prime64(p)) p += 2;
        if (p >= (1ULL << 44)) continue;
        uint64_t a = 1 + (splitmix64(&rng) % (p - 1));
        uint64_t b = 1 + (splitmix64(&rng) % (p - 1));
        uint64_t disc = (mod_mul(4, mod_mul(a, mod_mul(a, a, p), p), p) +
                         mod_mul(27, mod_mul(b, b, p), p)) % p;
        if (disc == 0) continue;
        /* Find a point P on curve */
        Pt P = {0, 0, 1};
        for (int tries = 0; tries < 20; tries++) {
            uint64_t x = splitmix64(&rng) % p;
            uint64_t rhs = (mod_mul(x, mod_mul(x, x, p), p) + mod_mul(a, x, p) + b) % p;
            if (rhs == 0) continue;
            if (mod_pow(rhs, (p - 1) / 2, p) != 1) continue;
            /* Tonelli-Shanks */
            uint64_t y;
            if (p % 4 == 3) {
                y = mod_pow(rhs, (p + 1) / 4, p);
            } else {
                uint64_t q = p - 1, s = 0;
                while ((q & 1) == 0) { q >>= 1; s++; }
                uint64_t z = 2;
                while (mod_pow(z, (p - 1) / 2, p) != p - 1) z++;
                uint64_t m = s, c = mod_pow(z, q, p);
                uint64_t t = mod_pow(rhs, q, p);
                uint64_t rr = mod_pow(rhs, (q + 1) / 2, p);
                while (t != 1) {
                    uint64_t i = 1, tt = mod_mul(t, t, p);
                    while (tt != 1) { tt = mod_mul(tt, tt, p); i++; }
                    uint64_t bb = c;
                    for (uint64_t e = 0; e < m - i - 1; e++) bb = mod_mul(bb, bb, p);
                    m = i; c = mod_mul(bb, bb, p);
                    t = mod_mul(t, c, p); rr = mod_mul(rr, bb, p);
                }
                y = rr;
            }
            if (mod_mul(y, y, p) == rhs) { P.x = x; P.y = y; P.inf = 0; break; }
        }
        if (P.inf) continue;
        uint64_t r = 0;
        if (!bsgs_order_candidate(p, a, P, &r)) continue;
        /* Print curve + 20 random targets */
        printf("%llu %llu %llu %llu %llu %llu",
               (unsigned long long)p, (unsigned long long)a, (unsigned long long)b,
               (unsigned long long)r, (unsigned long long)P.x, (unsigned long long)P.y);
        for (int ti = 0; ti < 20; ti++) {
            uint64_t n = 2 + (splitmix64(&rng) % (r - 3));
            printf(" %llu", (unsigned long long)n);
        }
        printf("\n");
        fflush(stdout);
        found++;
    }
    return 0;
}
