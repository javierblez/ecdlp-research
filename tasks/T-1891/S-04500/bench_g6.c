/*
 * bench_g6.c -- T-1891: per-step cost of the order-6 class walk on j = 0 curves
 * y^2 = x^3 + b over F_p, in ns and (by an external reader) Joules.
 *
 * The walk is identical for all backends: WALKERS affine points, each step adds one of
 * JUMP_J precomputed affine points T_idx with a mixed Jacobian addition (Z1 = 1, 4M + 2S),
 * the 64 Z values are inverted with one batched inversion (3(W-1)M + 1I), the points are
 * normalized (2M each), and in "fold" mode the G6 class is canonicalized: the x-coordinate
 * is replaced by min(x, w*x, w^2*x) (2M; w a primitive cube root of unity) and y by the
 * representative below (p-1)/2 (one comparison).  Backends:
 *   0 pseudo-Mersenne p = 2^k - c (fold reduction, integer form)
 *   1 Montgomery, R = 2^64 (order comparisons need a conversion out of Montgomery form)
 *   2 Barrett on a general prime (integer form)
 *
 * Build (one binary per backend and bit size):
 *   gcc -O3 -march=znver1 -std=gnu11 -DBACKEND=<0|1|2> -DK_BITS=<32|44|52> bench_g6.c -o bench
 * Usage: bench [steps_per_walker] [reps] [cpu] [fold] [seed] [--trace N | --selftest]
 */
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <sched.h>

typedef uint64_t u64;
typedef unsigned __int128 u128;

#include "params.h"

#ifndef BACKEND
#define BACKEND 0
#endif
#ifndef K_BITS
#define K_BITS 32
#endif

#if BACKEND == 0
#define MOD_P PM_P
#define OMEGA OMEGA_PM
#define CURVE_B CURVE_B_PM
#define X0 PM_X0
#define Y0 PM_Y0
#define TX PM_TX
#define TY PM_TY
#define BACKEND_NAME "pm"
#elif BACKEND == 1
#define MOD_P GEN_P
#define OMEGA OMEGA_GEN
#define CURVE_B CURVE_B_GEN
#define X0 GEN_X0
#define Y0 GEN_Y0
#define TX GEN_TX
#define TY GEN_TY
#define BACKEND_NAME "montgomery"
#else
#define MOD_P GEN_P
#define OMEGA OMEGA_GEN
#define CURVE_B CURVE_B_GEN
#define X0 GEN_X0
#define Y0 GEN_Y0
#define TX GEN_TX
#define TY GEN_TY
#define BACKEND_NAME "barrett"
#endif

#define PM_MASK ((K_BITS == 32) ? UINT64_C(0xffffffff) : ((UINT64_C(1) << K_BITS) - 1))

static inline u64 fadd(u64 a, u64 b) {
    u64 s = a + b;
    return s >= MOD_P ? s - MOD_P : s;
}

static inline u64 fsub(u64 a, u64 b) {
    return a >= b ? a - b : a + (MOD_P - b);
}

#if BACKEND == 0

static inline u64 fmul(u64 a, u64 b) {
    u128 z = (u128)a * b;
    u64 v = ((u64)z & PM_MASK) + PM_C * (u64)(z >> K_BITS);
    v = (v & PM_MASK) + PM_C * (v >> K_BITS);
    if (v >= MOD_P) v -= MOD_P;
    if (v >= MOD_P) v -= MOD_P;
    return v;
}
#define STD(x) (x)
#define TO_FORM(x) (x)

#elif BACKEND == 1

static inline u64 redc(u128 t) {
    u64 m = (u64)t * GEN_N0INV;
    u64 r = (u64)((t + (u128)m * MOD_P) >> 64);
    return r >= MOD_P ? r - MOD_P : r;
}
static inline u64 fmul(u64 a, u64 b) { return redc((u128)a * b); }
static inline u64 to_mont(u64 a) { return redc((u128)a * GEN_R2); }
#define STD(x) redc((u128)(x))
#define TO_FORM(x) to_mont(x)

#else

static inline u64 fmul(u64 a, u64 b) {
    u128 z = (u128)a * b;
    u128 q = ((z >> (K_BITS - 1)) * GEN_MU) >> (K_BITS + 1);
    u64 r = (u64)(z - q * MOD_P);
    if (r >= MOD_P) r -= MOD_P;
    if (r >= MOD_P) r -= MOD_P;
    return r;
}
#define STD(x) (x)
#define TO_FORM(x) (x)

#endif

static inline u64 fsqr(u64 a) { return fmul(a, a); }

/* Modular inverse of a standard-form value by the binary extended Euclid algorithm. */
static u64 inv_std(u64 a) {
    u64 u = a, v = MOD_P, x1 = 1, x2 = 0;
    while (u != 1 && v != 1) {
        while (!(u & 1)) {
            u >>= 1;
            x1 = (x1 & 1) ? (x1 + MOD_P) >> 1 : x1 >> 1;
        }
        while (!(v & 1)) {
            v >>= 1;
            x2 = (x2 & 1) ? (x2 + MOD_P) >> 1 : x2 >> 1;
        }
        if (u >= v) {
            u -= v;
            x1 = fsub(x1, x2);
        } else {
            v -= u;
            x2 = fsub(x2, x1);
        }
    }
    return u == 1 ? x1 : x2;
}

static inline u64 rng_next(u64 *s) {
    u64 x = *s;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    *s = x;
    return x * UINT64_C(2685821657736338715);
}

static u64 g_tx[JUMP_J], g_ty[JUMP_J], g_omega, g_b, g_one;

/* One walk of S steps over all walkers; returns a checksum to keep the work observable. */
static u64 walk(u64 *X, u64 *Y, long S, int fold, u64 seed, long trace_steps) {
    u64 XJ[WALKERS], YJ[WALKERS], Z3[WALKERS], ZI[WALKERS], pre[WALKERS + 1];
    u64 rng = seed, acc = 0;
    const u64 half = (MOD_P - 1) / 2;
    for (long s = 0; s < S; s++) {
        for (int w = 0; w < WALKERS; w++) {
            int idx = (int)(rng_next(&rng) >> 60);
            u64 H = fsub(g_tx[idx], X[w]);
            u64 HH = fsqr(H);
            u64 I4 = fadd(HH, HH);
            I4 = fadd(I4, I4);
            u64 Jm = fmul(H, I4);
            u64 r = fsub(g_ty[idx], Y[w]);
            r = fadd(r, r);
            u64 V = fmul(X[w], I4);
            u64 X3 = fsqr(r);
            X3 = fsub(X3, Jm);
            X3 = fsub(X3, V);
            X3 = fsub(X3, V);
            u64 t = fsub(V, X3);
            t = fmul(r, t);
            u64 u = fmul(Y[w], Jm);
            u = fadd(u, u);
            YJ[w] = fsub(t, u);
            XJ[w] = X3;
            Z3[w] = fadd(H, H);
        }
        /* Batched inversion of the 64 Z values (zeros are replaced by 1 and flagged). */
        pre[0] = g_one;
        for (int w = 0; w < WALKERS; w++) {
            if (STD(Z3[w]) == 0) Z3[w] = g_one;
            pre[w + 1] = fmul(pre[w], Z3[w]);
        }
        u64 inv = TO_FORM(inv_std(STD(pre[WALKERS])));
        for (int w = WALKERS - 1; w >= 0; w--) {
            ZI[w] = fmul(pre[w], inv);
            inv = fmul(inv, Z3[w]);
        }
        for (int w = 0; w < WALKERS; w++) {
            u64 zi = ZI[w], zi2 = fsqr(zi), zi3 = fmul(zi2, zi);
            X[w] = fmul(XJ[w], zi2);
            Y[w] = fmul(YJ[w], zi3);
            if (fold) {
                u64 xa = fmul(X[w], g_omega);
                u64 xb = fmul(xa, g_omega);
                u64 s0 = STD(X[w]), s1 = STD(xa), s2 = STD(xb), xc = X[w], sc = s0;
                if (s1 < sc) { sc = s1; xc = xa; }
                if (s2 < sc) { sc = s2; xc = xb; }
                X[w] = xc;
                if (STD(Y[w]) > half) Y[w] = fsub(0, Y[w]);
            }
            acc ^= X[w] ^ Y[w];
        }
        if (s < trace_steps) {
            printf("TRACE %d %ld %llu %llu\n", fold, s, (unsigned long long)STD(X[0]), (unsigned long long)STD(Y[0]));
        }
    }
    return acc;
}

static int on_curve_all(const u64 *X, const u64 *Y) {
    int n = 0;
    for (int w = 0; w < WALKERS; w++) {
        u64 lhs = fsqr(Y[w]);
        u64 rhs = fadd(fmul(fsqr(X[w]), X[w]), g_b);
        n += (lhs == rhs);
    }
    return n;
}

static long read_cur_freq_khz(int cpu) {
    char path[128], buf[64];
    snprintf(path, sizeof path, "/sys/devices/system/cpu/cpu%d/cpufreq/scaling_cur_freq", cpu);
    FILE *f = fopen(path, "r");
    if (!f) return -1;
    long v = -1;
    if (fgets(buf, sizeof buf, f)) v = atol(buf);
    fclose(f);
    return v;
}

static int selftest(void) {
    u64 s = 0x9e3779b97f4a7c15ULL;
    u128 ref;
    for (long i = 0; i < 2000000; i++) {
        u64 a = (rng_next(&s) & PM_MASK) % MOD_P, b = (rng_next(&s) & PM_MASK) % MOD_P;
        if (BACKEND == 1) {
            u64 ma = TO_FORM(a), mb = TO_FORM(b);
            u64 c = STD(fmul(ma, mb));
            ref = ((u128)a * b) % MOD_P;
            if (c != (u64)ref) return 0;
            if (STD(fadd(ma, mb)) != (u64)(((u128)a + b) % MOD_P)) return 0;
            if (STD(fsub(ma, mb)) != (u64)((a + (u128)MOD_P - b) % MOD_P)) return 0;
            u64 inv = STD(TO_FORM(inv_std(a)));
            if (a != 0 && fmul(ma, TO_FORM(inv)) != g_one) return 0;
        } else {
            ref = ((u128)a * b) % MOD_P;
            if (fmul(a, b) != (u64)ref) return 0;
            if (a != 0 && fmul(a, inv_std(a)) != 1) return 0;
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    long S = argc > 1 ? atol(argv[1]) : (1L << 20);
    int reps = argc > 2 ? atoi(argv[2]) : 5;
    int cpu = argc > 3 ? atoi(argv[3]) : 0;
    int fold = argc > 4 ? atoi(argv[4]) : 0;
    u64 seed = argc > 5 ? strtoull(argv[5], NULL, 10) : UINT64_C(0x5deece66d1234);
    if (argc > 6 && !strcmp(argv[6], "--selftest")) {
        g_one = TO_FORM(1);
        printf("%s selftest %s\n", BACKEND_NAME, selftest() ? "ok" : "FAIL");
        return 0;
    }
    long trace_steps = (argc > 7 && !strcmp(argv[6], "--trace")) ? atol(argv[7]) : 0;
    cpu_set_t set;
    CPU_ZERO(&set);
    CPU_SET(cpu, &set);
    if (sched_setaffinity(0, sizeof set, &set) != 0) {
        fprintf(stderr, "affinity failed\n");
        return 2;
    }
    for (int j = 0; j < JUMP_J; j++) {
        g_tx[j] = TO_FORM(TX[j]);
        g_ty[j] = TO_FORM(TY[j]);
    }
    g_omega = TO_FORM(OMEGA);
    g_b = TO_FORM(CURVE_B);
    g_one = TO_FORM(1);
    u64 X[WALKERS], Y[WALKERS];
    for (int w = 0; w < WALKERS; w++) {
        X[w] = TO_FORM(X0[w]);
        Y[w] = TO_FORM(Y0[w]);
    }
    g_one = TO_FORM(1);
    /* The reduction self-test runs only in --selftest mode so that the measured window holds
       nothing but the walk (process start, 64 warm-up steps, the timed walk, exit). */
    walk(X, Y, 64, fold, seed, 0);               /* warm-up: 64 steps, not timed */
    for (int rep = 0; rep < reps; rep++) {
        long f0 = read_cur_freq_khz(cpu);
        struct timespec t0, t1;
        clock_gettime(CLOCK_MONOTONIC, &t0);
        u64 acc = walk(X, Y, S, fold, seed + (u64)rep, trace_steps);
        clock_gettime(CLOCK_MONOTONIC, &t1);
        long f1 = read_cur_freq_khz(cpu);
        double ns = (double)(t1.tv_sec - t0.tv_sec) * 1e9 + (double)(t1.tv_nsec - t0.tv_nsec);
        long steps = S * WALKERS;
        printf("{\"backend\":\"%s\",\"k\":%d,\"fold\":%d,\"rep\":%d,\"steps\":%ld,\"ns\":%.0f,"
               "\"ns_per_step\":%.4f,\"cpu\":%d,\"freq_khz_start\":%ld,\"freq_khz_end\":%ld,"
               "\"on_curve\":%d,\"acc\":\"%llx\"}\n",
               BACKEND_NAME, K_BITS, fold, rep, steps, ns, ns / (double)steps, cpu, f0, f1,
               on_curve_all(X, Y), (unsigned long long)acc);
        fflush(stdout);
    }
    return 0;
}
