// Fresh exact resultant CRT engine for T-2174.
// For A prime, pair (a,b), computes Res(Phi_A, 1 + x^b + x^{(a+b) mod A}) mod q
// for splitting primes q = 1 (mod A), using O(A) product per prime in F_q.
// Compile: gcc -O3 -march=native -fopenmp -o res_crt res_crt.c
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <omp.h>

typedef unsigned __int128 u128;
typedef uint64_t u64;

static inline u64 mulmod(u64 a, u64 b, u64 mod) {
    return (u64)(((u128)a * b) % mod);
}
static inline u64 powmod(u64 a, u64 e, u64 mod) {
    u64 r = 1;
    while (e) {
        if (e & 1) r = mulmod(r, a, mod);
        e >>= 1;
        if (e) a = mulmod(a, a, mod);
    }
    return r;
}
static int is_prime64(u64 n) {
    if (n < 2) return 0;
    static const u64 small[] = {2,3,5,7,11,13,17,19,23,29,31,37};
    for (int i = 0; i < 12; i++) {
        if (n == small[i]) return 1;
        if (n % small[i] == 0) return 0;
    }
    u64 d = n - 1; int s = 0;
    while (!(d & 1)) { d >>= 1; s++; }
    // deterministic for 64-bit: bases 2, 325, 9375, 28178, 450775, 9780504, 1795265022
    static const u64 bases[] = {2ULL, 325ULL, 9375ULL, 28178ULL, 450775ULL, 9780504ULL, 1795265022ULL};
    for (int bi = 0; bi < 7; bi++) {
        u64 a = bases[bi] % n;
        if (a == 0) continue;
        u64 x = powmod(a, d, n);
        if (x == 1 || x == n - 1) continue;
        int comp = 1;
        for (int r = 1; r < s; r++) {
            x = mulmod(x, x, n);
            if (x == n - 1) { comp = 0; break; }
        }
        if (comp) return 0;
    }
    return 1;
}

// Res(Phi_A, f_{a,b}) mod q with w a primitive A-th root in F_q.
// product_{j=1}^{A-1} (1 + w^{j b} + w^{j(a+b)})
static u64 res_mod_splitting(u64 A, u64 a, u64 b, u64 q, u64 w) {
    u64 s = (a + b) % A;
    u64 wb = powmod(w, b, q);
    u64 ws = powmod(w, s, q);
    u64 cb = wb, cs = ws, acc = 1;
    for (u64 j = 1; j < A; j++) {
        u64 t = 1 + cb + cs;
        if (t >= q) t -= q;
        if (t >= q) t -= q;
        acc = mulmod(acc, t, q);
        cb = mulmod(cb, wb, q);
        cs = mulmod(cs, ws, q);
    }
    return acc;
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "usage: %s A a b [nprimes] [outfile]\n", argv[0]);
        return 2;
    }
    u64 A = strtoull(argv[1], NULL, 10);
    u64 a = strtoull(argv[2], NULL, 10);
    u64 b = strtoull(argv[3], NULL, 10);
    double log2_3 = log2(3.0);
    double bits = (double)(A - 1) * log2_3 + 2.0;
    long nprimes = (long)ceil(bits / 60.0) + 1;
    if (argc >= 5) nprimes = atol(argv[4]);
    const char *outfile = (argc >= 6) ? argv[5] : "residues.txt";

    // find nprimes splitting primes q = k*A + 1 with q in [2^60, 2^61)
    u64 lo = (1ULL << 60);
    u64 hi = (1ULL << 61);
    u64 k = (lo - 1 + A - 1) / A; // ceil((lo-1)/A)
    if ((k & 1) == 0) k++;        // A odd -> k even gives odd q? k*A odd*odd=odd, +1 even! Wait
    // A odd: k*A+1 odd iff k*A is even iff k is even. So k must be even.
    if (k & 1) k++;
    u64 *qs = malloc(sizeof(u64) * nprimes);
    u64 *ws = malloc(sizeof(u64) * nprimes);
    long found = 0;
    for (u64 kk = k; found < nprimes; kk += 2) {
        u64 q = kk * A + 1;
        if (q >= hi) { fprintf(stderr, "ran out of 61-bit primes\n"); return 3; }
        if (!is_prime64(q)) continue;
        u64 w = 0;
        for (u64 g = 2; ; g++) {
            u64 cand = powmod(g, (q - 1) / A, q);
            if (cand != 1) { w = cand; break; }
        }
        qs[found] = q; ws[found] = w; found++;
    }
    fprintf(stderr, "A=%llu a=%llu b=%llu nprimes=%ld (bits=%.0f)\n",
            (unsigned long long)A, (unsigned long long)a, (unsigned long long)b, nprimes, bits);

    u64 *res = malloc(sizeof(u64) * nprimes);
    double t0 = omp_get_wtime();
    #pragma omp parallel for schedule(dynamic, 8)
    for (long i = 0; i < nprimes; i++) {
        res[i] = res_mod_splitting(A, a, b, qs[i], ws[i]);
    }
    double t1 = omp_get_wtime();
    fprintf(stderr, "computed %ld residues in %.2f s\n", nprimes, t1 - t0);

    FILE *f = fopen(outfile, "w");
    if (!f) { perror("fopen"); return 4; }
    fprintf(f, "%llu %llu %llu %ld\n", (unsigned long long)A, (unsigned long long)a, (unsigned long long)b, nprimes);
    for (long i = 0; i < nprimes; i++) {
        fprintf(f, "%llu %llu\n", (unsigned long long)qs[i], (unsigned long long)res[i]);
    }
    fclose(f);
    fprintf(stderr, "wrote %s\n", outfile);
    return 0;
}
