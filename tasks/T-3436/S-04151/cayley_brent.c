/*
 * T-3436 additive Cayley walks on Z/rZ.
 * Step index = SplitMix64(walk_key xor state) mod m, so the walk is a function of state.
 * Brent recovers exact mu and lambda. T = mu + lambda.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t splitmix_hash(uint64_t z) {
    z += 0x9e3779b97f4a7c15ULL;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static uint64_t splitmix64(uint64_t *state) {
    return splitmix_hash((*state += 0x9e3779b97f4a7c15ULL) - 0x9e3779b97f4a7c15ULL);
}

/* The helper above double-adds. Use a direct generator instead. */
static uint64_t rng_next(uint64_t *state) {
    uint64_t z = (*state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static uint32_t step_index(uint64_t key, uint32_t state, int m) {
    return (uint32_t)(splitmix_hash(key ^ (uint64_t)state) % (uint64_t)m);
}

static uint32_t advance(uint32_t state, uint64_t key, const uint32_t *S, int m, uint32_t r) {
    uint32_t idx = step_index(key, state, m);
    uint32_t nxt = state + S[idx];
    if (nxt >= r) nxt -= r;
    return nxt;
}

static void brent(uint32_t start, uint64_t key, const uint32_t *S, int m, uint32_t r,
                  uint32_t *mu_out, uint32_t *lam_out) {
    uint32_t tortoise = start;
    uint32_t hare = advance(start, key, S, m, r);
    uint32_t power = 1, lam = 1;
    while (tortoise != hare) {
        if (power == lam) {
            tortoise = hare;
            power *= 2;
            lam = 0;
        }
        hare = advance(hare, key, S, m, r);
        lam++;
    }
    tortoise = start;
    hare = start;
    for (uint32_t i = 0; i < lam; i++) hare = advance(hare, key, S, m, r);
    uint32_t mu = 0;
    while (tortoise != hare) {
        tortoise = advance(tortoise, key, S, m, r);
        hare = advance(hare, key, S, m, r);
        mu++;
    }
    *mu_out = mu;
    *lam_out = lam;
}

static uint32_t oracle_T(uint32_t start, uint64_t key, const uint32_t *S, int m, uint32_t r) {
    /* visited stamp; r up to 16777213 */
    static uint32_t *seen = NULL;
    static uint32_t seen_n = 0;
    static uint32_t stamp = 1;
    if (seen_n < r) {
        free(seen);
        seen = (uint32_t *)calloc((size_t)r, sizeof(uint32_t));
        seen_n = r;
    }
    stamp++;
    if (stamp == 0) {
        memset(seen, 0, (size_t)r * sizeof(uint32_t));
        stamp = 1;
    }
    uint32_t x = start;
    uint32_t t = 0;
    while (seen[x] != stamp) {
        seen[x] = stamp;
        x = advance(x, key, S, m, r);
        t++;
    }
    return t;
}

static void draw_table(uint32_t r, int m, uint64_t seed, uint32_t *S) {
    uint64_t st = seed;
    unsigned char *in = (unsigned char *)calloc((size_t)r, 1);
    int n = 0;
    while (n < m) {
        uint32_t x = 1 + (uint32_t)(rng_next(&st) % (uint64_t)(r - 1));
        if (!in[x]) { in[x] = 1; S[n++] = x; }
    }
    free(in);
}

int main(void) {
    uint32_t primes[] = {4194301u, 16777213u};
    int ms[] = {4, 32, 64};
    uint64_t master = 34362026ULL;
    printf("r m table inst start mu lambda oracle\n");
    for (int pi = 0; pi < 2; pi++) {
        uint32_t r = primes[pi];
        for (int mi = 0; mi < 3; mi++) {
            int m = ms[mi];
            uint32_t S[64];
            for (int table = 0; table < 30; table++) {
                uint64_t tseed = master ^ ((uint64_t)r << 16) ^ ((uint64_t)m << 8) ^ (uint64_t)table;
                draw_table(r, m, tseed, S);
                for (int inst = 0; inst < 50; inst++) {
                    uint64_t wseed = master ^ 0xA5A5A5A5A5A5A5A5ULL ^ ((uint64_t)r << 20)
                        ^ ((uint64_t)m << 12) ^ ((uint64_t)table << 6) ^ (uint64_t)inst;
                    uint64_t st = wseed;
                    uint32_t start = 1 + (uint32_t)(rng_next(&st) % (uint64_t)(r - 1));
                    uint64_t key = rng_next(&st);
                    uint32_t mu, lam;
                    brent(start, key, S, m, r, &mu, &lam);
                    uint32_t oracle = 0;
                    if (inst == 0) {
                        oracle = oracle_T(start, key, S, m, r);
                        if (oracle != mu + lam) {
                            fprintf(stderr, "oracle mismatch r=%u m=%d table=%d brent=%u oracle=%u\n",
                                    r, m, table, mu + lam, oracle);
                            return 1;
                        }
                    }
                    printf("%u %d %d %d %u %u %u %u\n", r, m, table, inst, start, mu, lam, oracle);
                }
            }
            fprintf(stderr, "done r=%u m=%d\n", r, m);
        }
    }
    return 0;
}
