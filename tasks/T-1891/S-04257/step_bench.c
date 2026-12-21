/* Clean-room step benchmark for T-1891 (DeepSeek guest agent).
 * Step kernels:
 *   plain: x <- (x + s) mod p, then s <- s+1 mod p (nonzero)
 *   fold:  plain, then x <- min(x, lam*x mod p, lam^2*x mod p)
 * Reduction backends: 0 = pseudo-Mersenne p=2^k-c, 1 = Montgomery, 2 = Barrett.
 * All arithmetic is checked against unsigned __int128 % p in selftest().
 */
#define _GNU_SOURCE
#include <stdint.h>
#include <time.h>
#include <stdlib.h>
#include <pthread.h>
#include <sched.h>

typedef unsigned __int128 u128;

static volatile uint64_t g_sink;

static inline uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC_RAW, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static inline uint64_t reduce_pm(u128 x, uint64_t p, int k, uint64_t c) {
    const uint64_t mask = ((uint64_t)1 << k) - 1;
    uint64_t lo = (uint64_t)x & mask;
    uint64_t hi = (uint64_t)(x >> k);
    u128 y = (u128)lo + (u128)hi * c;
    while (y >= p) {
        uint64_t lo2 = (uint64_t)y & mask;
        uint64_t hi2 = (uint64_t)(y >> k);
        if (hi2 == 0) {
            y -= p;
        } else {
            y = (u128)lo2 + (u128)hi2 * c;
        }
    }
    return (uint64_t)y;
}

static inline uint64_t mont_mul(uint64_t aR, uint64_t bR, uint64_t p, uint64_t pinv, int k) {
    const uint64_t mask = ((uint64_t)1 << k) - 1;
    u128 t = (u128)aR * bR;
    uint64_t m = ((uint64_t)t * pinv) & mask;
    u128 u = (t + (u128)m * p) >> k;
    if (u >= p) u -= p;
    return (uint64_t)u;
}

/* Barrett: q = floor(x*mu / 2^(2k)), mu = floor(2^(2k)/p), x < p^2.
 * For k<=52, mu fits in 64 bits and x*mu is up to 156 bits, so use a 3-limb product. */
static inline uint64_t barrett_reduce(u128 x, uint64_t p, uint64_t mu, int shift) {
    uint64_t x0 = (uint64_t)x;
    uint64_t x1 = (uint64_t)(x >> 64);
    u128 t0 = (u128)x0 * mu;
    uint64_t l1a = (uint64_t)(t0 >> 64);
    u128 t1 = (u128)x1 * mu + l1a;
    uint64_t l1 = (uint64_t)t1;
    uint64_t l2 = (uint64_t)(t1 >> 64);
    u128 q;
    int rsh = shift - 64;
    if (rsh == 0) {
        q = (u128)l1 | ((u128)l2 << 64);
    } else {
        q = ((u128)l1 >> rsh) | ((u128)l2 << (64 - rsh));
    }
    u128 r = x - q * p;
    uint64_t rr = (uint64_t)r;
    if (rr >= p) rr -= p;
    if (rr >= p) rr -= p;
    return rr;
}

typedef struct {
    int mode;
    int k;
    uint64_t p, c, lam, lam2;
    uint64_t pinv, r2, lamR, lam2R;
    uint64_t mu;
    int shift;
} Params;

static void setup_params(Params *P, int mode, uint64_t p, int k, uint64_t c,
                         uint64_t lam, uint64_t lam2) {
    P->mode = mode; P->k = k; P->p = p; P->c = c; P->lam = lam; P->lam2 = lam2;
    P->pinv = 0; P->r2 = 0; P->lamR = 0; P->lam2R = 0;
    P->mu = 0; P->shift = 2 * k;
    if (mode == 1) {
        const uint64_t mask = ((uint64_t)1 << k) - 1;
        uint64_t inv = 1;
        for (int i = 0; i < 6; i++) inv *= 2 - p * inv;
        P->pinv = (uint64_t)(0 - inv) & mask;
        uint64_t R = (uint64_t)(((u128)1 << k) % p);
        P->r2 = (uint64_t)(((u128)R * R) % p);
        P->lamR = mont_mul(lam, P->r2, p, P->pinv, k);
        P->lam2R = mont_mul(lam2, P->r2, p, P->pinv, k);
    } else if (mode == 2) {
        u128 one = (u128)1 << (2 * k);
        P->mu = (uint64_t)(one / p);
    }
}

static inline uint64_t modmul_p(const Params *P, uint64_t a, uint64_t b) {
    if (P->mode == 0) return reduce_pm((u128)a * b, P->p, P->k, P->c);
    if (P->mode == 2) return barrett_reduce((u128)a * b, P->p, P->mu, P->shift);
    uint64_t aR = mont_mul(a, P->r2, P->p, P->pinv, P->k);
    uint64_t bR = mont_mul(b, P->r2, P->p, P->pinv, P->k);
    uint64_t cR = mont_mul(aR, bR, P->p, P->pinv, P->k);
    return mont_mul(cR, 1, P->p, P->pinv, P->k);
}

static inline uint64_t fold_step(const Params *P, uint64_t x) {
    if (P->mode == 1) {
        /* Fair Montgomery fold: share one input conversion.
         * xR = to_mont(x); t1R=xR*lamR; t2R=xR*lam2R; convert both out -> 5 mont_mul. */
        uint64_t xR = mont_mul(x, P->r2, P->p, P->pinv, P->k);
        uint64_t t1 = mont_mul(xR, P->lamR, P->p, P->pinv, P->k);
        uint64_t t2 = mont_mul(xR, P->lam2R, P->p, P->pinv, P->k);
        uint64_t x1 = mont_mul(t1, 1, P->p, P->pinv, P->k);
        uint64_t x2 = mont_mul(t2, 1, P->p, P->pinv, P->k);
        uint64_t m = x;
        if (x1 < m) m = x1;
        if (x2 < m) m = x2;
        return m;
    }
    uint64_t x1 = modmul_p(P, x, P->lam);
    uint64_t x2 = modmul_p(P, x, P->lam2);
    uint64_t m = x;
    if (x1 < m) m = x1;
    if (x2 < m) m = x2;
    return m;
}

double run_steps(int mode, int fold, uint64_t p, int k, uint64_t c,
                 uint64_t lam, uint64_t lam2, uint64_t seed, uint64_t n,
                 uint64_t *out_sink) {
    Params P;
    setup_params(&P, mode, p, k, c, lam, lam2);
    uint64_t x = 1 + (seed % (p - 1));
    uint64_t s = 1 + ((seed >> 7) % (p - 1));
    /* warmup (not counted as measured steps) */
    for (int i = 0; i < 1000; i++) {
        x += s; if (x >= p) x -= p;
        if (fold) x = fold_step(&P, x);
        s++; if (s >= p) s = 1;
    }
    /* prevent dead-code elimination of the warmup */
    g_sink = x ^ s;
    uint64_t t0 = now_ns();
    for (uint64_t i = 0; i < n; i++) {
        x += s;
        if (x >= p) x -= p;
        if (fold) x = fold_step(&P, x);
        s++;
        if (s >= p) s = 1;
    }
    uint64_t t1 = now_ns();
    g_sink = x ^ s;
    if (out_sink) *out_sink = x;
    return (double)(t1 - t0);
}

int selftest(int mode, int fold, uint64_t p, int k, uint64_t c,
             uint64_t lam, uint64_t lam2, int trials, uint64_t seed) {
    Params P;
    setup_params(&P, mode, p, k, c, lam, lam2);
    uint64_t state = seed ? seed : 0x9e3779b97f4a7c15ULL;
    int bad = 0;
    for (int i = 0; i < trials; i++) {
        state ^= state << 13; state ^= state >> 7; state ^= state << 17;
        uint64_t a = state % p;
        state ^= state << 13; state ^= state >> 7; state ^= state << 17;
        uint64_t b = state % p;
        uint64_t want = (uint64_t)(((u128)a * b) % p);
        uint64_t got = modmul_p(&P, a, b);
        if (got != want) bad++;
        if (fold) {
            uint64_t ref1 = (uint64_t)(((u128)a * lam) % p);
            uint64_t ref2 = (uint64_t)(((u128)a * lam2) % p);
            uint64_t ref = a;
            if (ref1 < ref) ref = ref1;
            if (ref2 < ref) ref = ref2;
            uint64_t gotf = fold_step(&P, a);
            if (gotf != ref) bad++;
        }
    }
    /* extremes */
    uint64_t vals[4] = {1, p - 1, p - 2, p / 2};
    for (int i = 0; i < 4; i++) {
        for (int j = 0; j < 4; j++) {
            uint64_t a = vals[i], b = vals[j];
            uint64_t want = (uint64_t)(((u128)a * b) % p);
            if (modmul_p(&P, a, b) != want) bad++;
        }
        uint64_t ref1 = (uint64_t)(((u128)vals[i] * lam) % p);
        uint64_t ref2 = (uint64_t)(((u128)vals[i] * lam2) % p);
        uint64_t ref = vals[i];
        if (ref1 < ref) ref = ref1;
        if (ref2 < ref) ref = ref2;
        if (fold_step(&P, vals[i]) != ref) bad++;
    }
    return bad;
}

typedef struct {
    int cpu, mode, fold, k;
    uint64_t p, c, lam, lam2, seed, n;
    pthread_barrier_t *bar;
    double elapsed_ns;
    double cpu_ns;
    uint64_t sink;
} PArg;

static void *pworker(void *vp) {
    PArg *A = (PArg *)vp;
    cpu_set_t set;
    CPU_ZERO(&set);
    CPU_SET(A->cpu, &set);
    pthread_setaffinity_np(pthread_self(), sizeof(set), &set);
    Params P;
    setup_params(&P, A->mode, A->p, A->k, A->c, A->lam, A->lam2);
    uint64_t x = 1 + (A->seed % (A->p - 1));
    uint64_t s = 1 + ((A->seed >> 7) % (A->p - 1));
    for (int i = 0; i < 1000; i++) {
        x += s; if (x >= A->p) x -= A->p;
        if (A->fold) x = fold_step(&P, x);
        s++; if (s >= A->p) s = 1;
    }
    pthread_barrier_wait(A->bar);
    struct timespec w0, w1, c0, c1;
    clock_gettime(CLOCK_MONOTONIC_RAW, &w0);
    clock_gettime(CLOCK_THREAD_CPUTIME_ID, &c0);
    for (uint64_t i = 0; i < A->n; i++) {
        x += s;
        if (x >= A->p) x -= A->p;
        if (A->fold) x = fold_step(&P, x);
        s++;
        if (s >= A->p) s = 1;
    }
    clock_gettime(CLOCK_THREAD_CPUTIME_ID, &c1);
    clock_gettime(CLOCK_MONOTONIC_RAW, &w1);
    A->elapsed_ns = (double)(w1.tv_sec - w0.tv_sec) * 1e9 + (double)(w1.tv_nsec - w0.tv_nsec);
    A->cpu_ns = (double)(c1.tv_sec - c0.tv_sec) * 1e9 + (double)(c1.tv_nsec - c0.tv_nsec);
    A->sink = x ^ s;
    return NULL;
}

double run_parallel(int nthreads, const int *cpus, int mode, int fold,
                    uint64_t p, int k, uint64_t c, uint64_t lam, uint64_t lam2,
                    uint64_t seed, uint64_t n_per_thread,
                    uint64_t *out_sink, uint64_t *out_total_steps,
                    double *out_sum_cpu_ns, double *out_max_wall_ns) {
    if (nthreads < 1 || nthreads > 32) return -1.0;
    pthread_t th[32];
    PArg A[32];
    pthread_barrier_t bar;
    pthread_barrier_init(&bar, NULL, (unsigned)nthreads);
    for (int i = 0; i < nthreads; i++) {
        A[i].cpu = cpus[i];
        A[i].mode = mode; A[i].fold = fold; A[i].k = k;
        A[i].p = p; A[i].c = c; A[i].lam = lam; A[i].lam2 = lam2;
        A[i].seed = seed + (uint64_t)i * 7919ULL;
        A[i].n = n_per_thread;
        A[i].bar = &bar;
        A[i].elapsed_ns = 0.0; A[i].cpu_ns = 0.0; A[i].sink = 0;
        pthread_create(&th[i], NULL, pworker, &A[i]);
    }
    double max_ns = 0.0, sum_cpu = 0.0;
    uint64_t xs = 0;
    for (int i = 0; i < nthreads; i++) {
        pthread_join(th[i], NULL);
        if (A[i].elapsed_ns > max_ns) max_ns = A[i].elapsed_ns;
        sum_cpu += A[i].cpu_ns;
        xs ^= A[i].sink;
    }
    pthread_barrier_destroy(&bar);
    if (out_sink) *out_sink = xs;
    if (out_total_steps) *out_total_steps = (uint64_t)nthreads * n_per_thread;
    if (out_sum_cpu_ns) *out_sum_cpu_ns = sum_cpu;
    if (out_max_wall_ns) *out_max_wall_ns = max_ns;
    return max_ns;
}
