#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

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
    uint64_t r = 1 % m; a %= m;
    while (e) { if (e & 1) r = mod_mul(r, a, m); a = mod_mul(a, a, m); e >>= 1; }
    return r;
}

static int is_prime64(uint64_t n) {
    if (n < 2) return 0;
    static const uint64_t sm[] = {2,3,5,7,11,13,17,19,23,29,31,37};
    for (int i = 0; i < 12; i++) {
        if (n == sm[i]) return 1;
        if (n % sm[i] == 0) return 0;
    }
    uint64_t d = n - 1; int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    for (int i = 0; i < 12; i++) {
        uint64_t x = mod_pow(sm[i], d, n);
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

/* Cornacchia for p = a^2 + 3*b^2 (p = 1 mod 3) -> returns (u, v) with 4p = u^2 + 3v^2, u = 2a, v = 2b */
static int cornacchia_3(uint64_t p, int64_t *out_a, int64_t *out_b) {
    /* Find x with x^2 = -3 mod p */
    uint64_t d = p - 3;
    if (mod_pow(d, (p - 1) / 2, p) != 1) return 0;
    uint64_t x;
    if (p % 4 == 3) {
        x = mod_pow(d, (p + 1) / 4, p);
    } else {
        uint64_t q = p - 1, s = 0;
        while ((q & 1) == 0) { q >>= 1; s++; }
        uint64_t z = 2;
        while (mod_pow(z, (p - 1) / 2, p) != p - 1) z++;
        uint64_t m = s, c = mod_pow(z, q, p), t = mod_pow(d, q, p), r = mod_pow(d, (q + 1) / 2, p);
        while (t != 1) {
            uint64_t i = 1, tt = mod_mul(t, t, p);
            while (tt != 1) { tt = mod_mul(tt, tt, p); i++; }
            uint64_t bb = c;
            for (uint64_t e = 0; e < m - i - 1; e++) bb = mod_mul(bb, bb, p);
            m = i; c = mod_mul(bb, bb, p); t = mod_mul(t, c, p); r = mod_mul(r, bb, p);
        }
        x = r;
    }
    if (x < p / 2) x = p - x;
    uint64_t lim = isqrt64(p);
    uint64_t r0 = p, r1 = x;
    while (r1 > lim) {
        uint64_t r2 = r0 % r1;
        r0 = r1; r1 = r2;
    }
    uint64_t rem = p - r1 * r1;
    if (rem % 3 != 0) return 0;
    uint64_t b2 = rem / 3;
    uint64_t b = isqrt64(b2);
    if (b * b != b2) return 0;
    *out_a = (int64_t)r1;
    *out_b = (int64_t)b;
    return 1;
}

typedef struct { uint64_t x, y; int inf; } Pt;

static Pt ec_add(Pt P, Pt Q, uint64_t p) {
    if (P.inf) return Q;
    if (Q.inf) return P;
    uint64_t lam;
    if (P.x == Q.x) {
        if ((P.y + Q.y) % p == 0) { Pt O = {0, 0, 1}; return O; }
        lam = mod_mul(mod_mul(3, mod_mul(P.x, P.x, p), p), mod_pow((2 * P.y) % p, p - 2, p), p);
    } else {
        lam = mod_mul((Q.y + p - P.y) % p, mod_pow((Q.x + p - P.x) % p, p - 2, p), p);
    }
    uint64_t x3 = (mod_mul(lam, lam, p) + 2 * p - P.x - Q.x) % p;
    uint64_t y3 = (mod_mul(lam, (P.x + p - x3) % p, p) + p - P.y) % p;
    Pt R = {x3, y3, 0};
    return R;
}

static Pt ec_mul(uint64_t k, Pt P, uint64_t p) {
    Pt res = {0, 0, 1}, cur = P;
    while (k) { if (k & 1) res = ec_add(res, cur, p); cur = ec_add(cur, cur, p); k >>= 1; }
    return res;
}

static uint64_t tonelli(uint64_t rhs, uint64_t p) {
    if (p % 4 == 3) return mod_pow(rhs, (p + 1) / 4, p);
    uint64_t q = p - 1, s = 0;
    while ((q & 1) == 0) { q >>= 1; s++; }
    uint64_t z = 2;
    while (mod_pow(z, (p - 1) / 2, p) != p - 1) z++;
    uint64_t m = s, c = mod_pow(z, q, p), t = mod_pow(rhs, q, p), r = mod_pow(rhs, (q + 1) / 2, p);
    while (t != 1) {
        uint64_t i = 1, tt = mod_mul(t, t, p);
        while (tt != 1) { tt = mod_mul(tt, tt, p); i++; }
        uint64_t bb = c;
        for (uint64_t e = 0; e < m - i - 1; e++) bb = mod_mul(bb, bb, p);
        m = i; c = mod_mul(bb, bb, p); t = mod_mul(t, c, p); r = mod_mul(r, bb, p);
    }
    return r;
}

static uint64_t cube_root(uint64_t mod) {
    for (uint64_t g = 2; ; g++) {
        uint64_t w = mod_pow(g, (mod - 1) / 3, mod);
        if (w != 1 && mod_pow(w, 3, mod) == 1) return w;
    }
}

int main(void) {
    uint64_t rng = 0x54313835364a3043ULL;
    int bits_arr[2] = {44, 48};
    for (int bi = 0; bi < 2; bi++) {
        int bits = bits_arr[bi];
        uint64_t two_k = 1ULL << bits;
        int got = 0;
        for (uint64_t c = 1; c < 16384 && got < 20; c += 2) {
            uint64_t p = two_k - c;
            if (p % 3 != 1 || !is_prime64(p)) continue;
            int64_t a, bb;
            if (!cornacchia_3(p, &a, &bb)) continue;
            /* 6 possible twist traces: ±2a, ±(a + 3b), ±(a - 3b) */
            int64_t cands[6] = { 2*a, -2*a, a+3*bb, -(a+3*bb), a-3*bb, -(a-3*bb) };
            uint64_t prime_r = 0;
            for (int i = 0; i < 6; i++) {
                uint64_t r = (uint64_t)((int64_t)(p + 1) - cands[i]);
                if (is_prime64(r) && (r - 1) % 3 == 0 && (u128)r * (u128)r > (u128)16 * (u128)p) {
                    prime_r = r; break;
                }
            }
            if (!prime_r) continue;
            /* Find b in 1..2000 so a random point P on y^2=x^3+b satisfies [prime_r]P = O */
            uint64_t found_b = 0; Pt P = {0, 0, 1};
            for (uint64_t cb = 1; cb < 500; cb++) {
                Pt Q = {0, 0, 1};
                for (uint64_t x = 1; x < 40; x++) {
                    uint64_t rhs = (mod_mul(x, mod_mul(x, x, p), p) + cb) % p;
                    if (rhs != 0 && mod_pow(rhs, (p - 1) / 2, p) == 1) {
                        Q.x = x; Q.y = tonelli(rhs, p); Q.inf = 0; break;
                    }
                }
                if (Q.inf) continue;
                if (ec_mul(prime_r, Q, p).inf) {
                    found_b = cb; P = Q; break;
                }
            }
            if (!found_b) continue;
            uint64_t beta = cube_root(p);
            uint64_t lam = cube_root(prime_r);
            Pt phiP = { mod_mul(beta, P.x, p), P.y, 0 };
            Pt lamP = ec_mul(lam, P, p);
            if (lamP.inf || lamP.x != phiP.x || lamP.y != phiP.y) lam = mod_mul(lam, lam, prime_r);
            lamP = ec_mul(lam, P, p);
            if (lamP.inf || lamP.x != phiP.x || lamP.y != phiP.y) continue;
            printf("%d %llu %llu %llu %llu %llu %llu %llu %llu",
                   bits, (unsigned long long)c, (unsigned long long)p,
                   (unsigned long long)found_b, (unsigned long long)prime_r,
                   (unsigned long long)P.x, (unsigned long long)P.y,
                   (unsigned long long)beta, (unsigned long long)lam);
            for (int ti = 0; ti < 8; ti++) {
                uint64_t n = 2 + (splitmix64(&rng) % (prime_r - 3));
                printf(" %llu", (unsigned long long)n);
            }
            printf("\n");
            got++;
        }
        fprintf(stderr, "bits=%d got=%d\n", bits, got);
    }
    return 0;
}
