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

static uint64_t gcd64(uint64_t a, uint64_t b) {
    while (b) { uint64_t t = a % b; a = b; b = t; }
    return a;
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

static uint64_t tonelli(uint64_t rhs, uint64_t p) {
    if (rhs == 0) return 0;
    if (p % 4 == 3) return mod_pow(rhs, (p + 1) / 4, p);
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
    return rr;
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

static uint64_t exact_point_order(uint64_t mult, Pt P, uint64_t a, uint64_t p) {
    uint64_t ord = mult;
    /* Factor ord by trial division (ord <= 2^29) */
    uint64_t tmp = ord;
    for (uint64_t f = 2; f * f <= tmp; f += (f == 2 ? 1 : 2)) {
        if (tmp % f == 0) {
            while (tmp % f == 0) tmp /= f;
            while (ord % f == 0 && ec_mul(ord / f, P, a, p).inf) ord /= f;
        }
    }
    if (tmp > 1 && ord % tmp == 0 && ec_mul(ord / tmp, P, a, p).inf) ord /= tmp;
    return ord;
}

typedef struct { uint64_t key; int32_t j; } HSE;

/* Compute exact order of P using BSGS in Hasse interval [p+1-hw, p+1+hw] */
static uint64_t bsgs_mult(uint64_t p, uint64_t a, Pt P, uint64_t lo, uint64_t hi) {
    uint64_t span = hi - lo;
    int64_t M = (int64_t)isqrt64(span) + 2;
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
    Pt G = ec_mul((uint64_t)(2 * M), P, a, p);
    Pt R = ec_mul(lo, P, a, p);
    int64_t nsteps = (int64_t)(span / (uint64_t)(2 * M)) + 2;
    uint64_t found = 0;
    for (int64_t i = 0; i <= nsteps; i++) {
        uint64_t base = lo + (uint64_t)i * (uint64_t)(2 * M);
        if (R.inf) {
            if (base >= lo && base <= hi) { found = base; break; }
        } else {
            uint64_t k = R.x + 1ULL;
            size_t pos = ((k * 0x9e3779b97f4a7c15ULL) >> 32) & mask;
            while (tab[pos].key != 0) {
                if (tab[pos].key == k) {
                    int32_t j = tab[pos].j;
                    if (base + (uint64_t)j >= lo && base + (uint64_t)j <= hi && ec_mul(base + (uint64_t)j, P, a, p).inf) {
                        found = base + (uint64_t)j; break;
                    }
                    if (base >= (uint64_t)j && base - (uint64_t)j >= lo && base - (uint64_t)j <= hi && ec_mul(base - (uint64_t)j, P, a, p).inf) {
                        found = base - (uint64_t)j; break;
                    }
                }
                pos = (pos + 1) & mask;
            }
            if (found) break;
        }
        R = ec_add(R, G, a, p);
    }
    free(tab);
    return found;
}

/* Exact #E(F_p) via Mestre's theorem (BSGS on E and quadratic twist E', taking lcm of point orders). */
static uint64_t curve_order(uint64_t p, uint64_t a, uint64_t b, uint64_t d_nqr, uint64_t *rng) {
    uint64_t hw = 2 * isqrt64(p) + 2;
    uint64_t lo = p + 1 - hw;
    uint64_t hi = p + 1 + hw;
    uint64_t atw = mod_mul(a, mod_mul(d_nqr, d_nqr, p), p);
    uint64_t btw = mod_mul(b, mod_mul(d_nqr, mod_mul(d_nqr, d_nqr, p), p), p);
    uint64_t L_e = 1, L_t = 1;
    while (1) {
        /* Count multiples of L_e in [lo, hi] */
        uint64_t first = ((lo + L_e - 1) / L_e) * L_e;
        if (first <= hi && first + L_e > hi) return first;
        /* Count multiples of L_t in [lo, hi] (twist order = 2*(p+1) - N) */
        uint64_t first_t = ((lo + L_t - 1) / L_t) * L_t;
        if (first_t <= hi && first_t + L_t > hi) return 2 * (p + 1) - first_t;
        /* Sample random point on E */
        for (int tries = 0; tries < 20; tries++) {
            uint64_t x = splitmix64(rng) % p;
            uint64_t rhs = (mod_mul(x, mod_mul(x, x, p), p) + mod_mul(a, x, p) + b) % p;
            if (rhs == 0) {
                uint64_t g = gcd64(L_e, 2);
                L_e = (L_e / g) * 2;
                break;
            }
            if (mod_pow(rhs, (p - 1) / 2, p) == 1) {
                Pt P = {x, tonelli(rhs, p), 0};
                if (!ec_mul(L_e, P, a, p).inf) {
                    uint64_t mult = bsgs_mult(p, a, P, lo, hi);
                    uint64_t ord = exact_point_order(mult, P, a, p);
                    uint64_t g = gcd64(L_e, ord);
                    L_e = (L_e / g) * ord;
                }
                break;
            } else {
                /* x gives a point on the quadratic twist d*y^2 = x^3+ax+b -> (d*x, d^2*sqrt(rhs/d)) */
                uint64_t rhs_tw = (mod_mul(mod_mul(d_nqr, x, p), mod_mul(mod_mul(d_nqr, x, p), mod_mul(d_nqr, x, p), p), p)
                                   + mod_mul(atw, mod_mul(d_nqr, x, p), p) + btw) % p;
                Pt Q = {mod_mul(d_nqr, x, p), tonelli(rhs_tw, p), 0};
                if (!ec_mul(L_t, Q, atw, p).inf) {
                    uint64_t mult = bsgs_mult(p, atw, Q, lo, hi);
                    uint64_t ord = exact_point_order(mult, Q, atw, p);
                    uint64_t g = gcd64(L_t, ord);
                    L_t = (L_t / g) * ord;
                }
                break;
            }
        }
    }
}

int main(void) {
    uint64_t rng = 0x54323732304d4155ULL; /* "T2720MAU" */
    int bits_arr[2] = {24, 28};
    for (int bi = 0; bi < 2; bi++) {
        int bits = bits_arr[bi];
        uint64_t lo = (1ULL << (bits - 1));
        uint64_t hi = (1ULL << bits) - 1;
        uint64_t span = hi - lo;
        for (int pi = 0; pi < 20; pi++) {
            uint64_t r = lo + (splitmix64(&rng) % span);
            r |= 1ULL;
            while (!is_prime64(r) || r > hi) {
                r += 2;
                if (r > hi) r = lo | 1ULL;
            }
            uint64_t d_nqr = 2;
            while (mod_pow(d_nqr, (r - 1) / 2, r) != r - 1) d_nqr++;
            printf("%llu %llu", (unsigned long long)r, (unsigned long long)d_nqr);
            int got = 0;
            while (got < 200) {
                uint64_t a = splitmix64(&rng) % r;
                uint64_t b = splitmix64(&rng) % r;
                uint64_t disc = (mod_mul(4, mod_mul(a, mod_mul(a, a, r), r), r) +
                                 mod_mul(27, mod_mul(b, b, r), r)) % r;
                if (disc == 0) continue;
                uint64_t N = curve_order(r, a, b, d_nqr, &rng);
                int64_t tr = (int64_t)(r + 1) - (int64_t)N;
                printf(" %llu %llu %lld", (unsigned long long)a, (unsigned long long)b, (long long)tr);
                got++;
            }
            printf("\n");
            fflush(stdout);
        }
    }
    return 0;
}
