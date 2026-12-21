#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/*
 * Clean-room parameterized-J (power of 2, <= 2048) pseudo-Mersenne G6 DP Pollard-rho
 * benchmark for testing confluent vs non-confluent cycle-escape laws:
 *   emode=0: (last_idx + 1) & (J-1), hist reset (baseline, nearly confluent)
 *   emode=1: splitmix64(&rng_w) & (J-1), no hist reset (non-confluent PRNG)
 *   emode=2: (last_idx + 1 + hash_x(escapes) % (J-1)) & (J-1), hist reset (non-confluent global counter)
 *   emode=3: (hash_x(rx) + 1) & (J-1), NO hist reset (strictly state-functional / confluent)
 *   emode=4: (hash_x(rx) + 1 + (hash_x2(rx) % (J-1))) & (J-1), NO hist reset (strictly state-functional 2-hash)
 *   emode=5: (last_idx + 1 + (hash_x2(rx) % (J-1))) & (J-1), hist reset (last_idx + state-hash, no global counter)
 *
 * Also logs exact lag-2 escape count (esc_lag2), lag>2 escape count, and unique cycle merges.
 */

typedef unsigned __int128 u128;

static inline uint64_t splitmix64(uint64_t *state) {
    uint64_t z = (*state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static inline uint64_t hash_x(uint64_t rx) {
    uint64_t z = rx;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static inline uint64_t hash_x2(uint64_t rx) {
    uint64_t z = rx ^ 0xd1b54a32d192ed03ULL;
    z = (z ^ (z >> 29)) * 0x94d049bb133111ebULL;
    z = (z ^ (z >> 32)) * 0xbf58476d1ce4e5b9ULL;
    return z ^ (z >> 31);
}

typedef struct {
    int bits;
    uint64_t c, mask, p, r, b, beta, beta2, lam, lam2;
    uint64_t lam_m, lam2_m, r_ninv, r_r2, half_p;
} PMCtx;

static inline uint64_t pm_red(u128 t, const PMCtx *mc) {
    uint64_t lo = (uint64_t)t & mc->mask;
    uint64_t hi = (uint64_t)(t >> mc->bits);
    uint64_t s = lo + hi * mc->c;
    uint64_t s2 = (s & mc->mask) + (s >> mc->bits) * mc->c;
    if (s2 >= mc->p) s2 -= mc->p;
    if (s2 >= mc->p) s2 -= mc->p;
    return s2;
}

static inline uint64_t pm_mul(uint64_t a, uint64_t b, const PMCtx *mc) {
    return pm_red((u128)a * (u128)b, mc);
}

static inline uint64_t pm_add(uint64_t a, uint64_t b, uint64_t p) {
    uint64_t s = a + b;
    return (s >= p) ? (s - p) : s;
}

static inline uint64_t pm_sub(uint64_t a, uint64_t b, uint64_t p) {
    return (a >= b) ? (a - b) : (a + p - b);
}

static uint64_t mod_pow64(uint64_t base, uint64_t exp, uint64_t mod) {
    uint64_t res = 1 % mod;
    base %= mod;
    while (exp) {
        if (exp & 1) res = (uint64_t)(((u128)res * (u128)base) % mod);
        base = (uint64_t)(((u128)base * (u128)base) % mod);
        exp >>= 1;
    }
    return res;
}

static inline uint64_t pm_inv(uint64_t a, const PMCtx *mc) {
    uint64_t res = 1, base = a, exp = mc->p - 2;
    while (exp) {
        if (exp & 1) res = pm_mul(res, base, mc);
        base = pm_mul(base, base, mc);
        exp >>= 1;
    }
    return res;
}

static inline uint64_t r_add(uint64_t a, uint64_t b, uint64_t r) {
    uint64_t s = a + b;
    return (s >= r) ? (s - r) : s;
}

static inline uint64_t r_sub(uint64_t a, uint64_t b, uint64_t r) {
    return (a >= b) ? (a - b) : (a + r - b);
}

static inline uint64_t r_neg(uint64_t a, uint64_t r) {
    return a == 0 ? 0 : (r - a);
}

static inline uint64_t r_mul(uint64_t a, uint64_t b, uint64_t r) {
    return (uint64_t)(((u128)a * (u128)b) % r);
}

static inline uint64_t r_mont_redc(u128 t, uint64_t r, uint64_t ninv) {
    uint64_t m = (uint64_t)t * ninv;
    uint64_t res = (uint64_t)((t + (u128)m * (u128)r) >> 64);
    return (res >= r) ? (res - r) : res;
}

static inline uint64_t r_mont_mul(uint64_t a, uint64_t b, uint64_t r, uint64_t ninv) {
    return r_mont_redc((u128)a * (u128)b, r, ninv);
}

typedef struct { uint64_t x, y; int inf; } ECPt;

static ECPt ec_add_s(ECPt P, ECPt Q, const PMCtx *mc) {
    if (P.inf) return Q;
    if (Q.inf) return P;
    uint64_t p = mc->p, lam;
    if (P.x == Q.x) {
        if (pm_add(P.y, Q.y, p) == 0) { ECPt O = {0, 0, 1}; return O; }
        uint64_t xx = pm_mul(P.x, P.x, mc);
        lam = pm_mul(pm_add(pm_add(xx, xx, p), xx, p), pm_inv(pm_add(P.y, P.y, p), mc), mc);
    } else {
        lam = pm_mul(pm_sub(Q.y, P.y, p), pm_inv(pm_sub(Q.x, P.x, p), mc), mc);
    }
    uint64_t x3 = pm_sub(pm_sub(pm_mul(lam, lam, mc), P.x, p), Q.x, p);
    uint64_t y3 = pm_sub(pm_mul(lam, pm_sub(P.x, x3, p), mc), P.y, p);
    ECPt R = {x3, y3, 0};
    return R;
}

static ECPt ec_mul_s(uint64_t k, ECPt P, const PMCtx *mc) {
    k %= mc->r;
    ECPt res = {0, 0, 1}, cur = P;
    while (k) {
        if (k & 1) res = ec_add_s(res, cur, mc);
        cur = ec_add_s(cur, cur, mc);
        k >>= 1;
    }
    return res;
}

static int g_ord = 6;
static int g_Lavoid = 16;
static inline void canon_g6(uint64_t *x, uint64_t *y, uint64_t *a, uint64_t *b, const PMCtx *mc) {
    uint64_t x0 = *x, cx = x0;
    int e = 0;
    if (g_ord == 6) {
        uint64_t x1 = pm_mul(x0, mc->beta, mc);
        uint64_t x2 = pm_mul(x0, mc->beta2, mc);
        if (x0 <= x1 && x0 <= x2) { cx = x0; e = 0; }
        else if (x1 <= x2) { cx = x1; e = 1; }
        else { cx = x2; e = 2; }
    }
    uint64_t cy = *y;
    int neg = 0;
    if (cy > mc->half_p) { cy = mc->p - cy; neg = 1; }
    *x = cx; *y = cy;
    uint64_t r = mc->r;
    if (e == 0) {
        if (neg) { *a = r_neg(*a, r); *b = r_neg(*b, r); }
    } else {
        uint64_t lm = (e == 1) ? mc->lam_m : mc->lam2_m;
        uint64_t na = r_mont_mul(*a, lm, r, mc->r_ninv);
        uint64_t nb = r_mont_mul(*b, lm, r, mc->r_ninv);
        if (neg) { na = r_neg(na, r); nb = r_neg(nb, r); }
        *a = na; *b = nb;
    }
}

typedef struct { uint64_t key, a, b; } DPEntry;
typedef struct { DPEntry *tab; size_t mask, count, cap; } DPTable;

static void dp_init(DPTable *t, size_t cap_pow2) {
    t->cap = (size_t)1 << cap_pow2;
    t->mask = t->cap - 1;
    t->count = 0;
    t->tab = (DPEntry *)calloc(t->cap, sizeof(DPEntry));
}
static void dp_free(DPTable *t) { free(t->tab); t->tab = NULL; }
static void dp_grow(DPTable *t) {
    size_t ncap = t->cap * 2;
    DPEntry *ntab = (DPEntry *)calloc(ncap, sizeof(DPEntry));
    size_t nmask = ncap - 1;
    for (size_t i = 0; i < t->cap; i++) {
        if (t->tab[i].key != 0) {
            size_t pos = ((t->tab[i].key * 0x9e3779b97f4a7c15ULL) >> 32) & nmask;
            while (ntab[pos].key != 0) pos = (pos + 1) & nmask;
            ntab[pos] = t->tab[i];
        }
    }
    free(t->tab); t->tab = ntab; t->cap = ncap; t->mask = nmask;
}
static inline int dp_hit(DPTable *t, uint64_t cx, uint64_t a, uint64_t b, uint64_t *oa, uint64_t *ob) {
    if ((t->count + 1) * 10 >= t->cap * 7) dp_grow(t);
    uint64_t k = cx + 1ULL;
    size_t pos = ((k * 0x9e3779b97f4a7c15ULL) >> 32) & t->mask;
    while (t->tab[pos].key != 0) {
        if (t->tab[pos].key == k) { *oa = t->tab[pos].a; *ob = t->tab[pos].b; return 1; }
        pos = (pos + 1) & t->mask;
    }
    t->tab[pos].key = k; t->tab[pos].a = a; t->tab[pos].b = b; t->count++;
    return 0;
}

#define W_WALK 64
#define MAX_J 2048
#define HIST_SZ 32
#define HIST_MASK 31

static void run_one(int id, int ci, int ti, int bits, uint64_t c, uint64_t p, uint64_t b,
                    uint64_t r, uint64_t px, uint64_t py, uint64_t beta, uint64_t lam,
                    uint64_t sec, int jtab, int db, int emode, uint64_t sj, uint64_t sw) {
    if (jtab < 4 || jtab > MAX_J || (jtab & (jtab - 1)) != 0) {
        fprintf(stderr, "invalid jtab=%d\n", jtab);
        exit(1);
    }
    int jmask = jtab - 1;
    int jm1 = jtab - 1;

    PMCtx mc;
    mc.bits = bits; mc.c = c; mc.mask = (1ULL << bits) - 1ULL;
    mc.p = p; mc.r = r; mc.b = b;
    mc.beta = beta; mc.beta2 = pm_mul(beta, beta, &mc);
    mc.lam = lam; mc.lam2 = r_mul(lam, lam, r);
    uint64_t rinv = 1;
    for (int i = 0; i < 6; i++) rinv *= 2 - r * rinv;
    mc.r_ninv = (uint64_t)(0ULL - rinv);
    uint64_t r_one = (uint64_t)(((u128)1 << 64) % r);
    mc.r_r2 = (uint64_t)(((u128)r_one * (u128)r_one) % r);
    mc.lam_m = r_mont_mul(lam, mc.r_r2, r, mc.r_ninv);
    mc.lam2_m = r_mont_mul(mc.lam2, mc.r_r2, r, mc.r_ninv);
    mc.half_p = p >> 1;

    ECPt P = { px, py, 0 };
    ECPt Q = ec_mul_s(sec, P, &mc);

    uint64_t jx[MAX_J], jy[MAX_J], ja[MAX_J], jb[MAX_J];
    uint64_t rng_j = sj;
    for (int i = 0; i < jtab; i++) {
        uint64_t da = 1ULL + (splitmix64(&rng_j) % (r - 1ULL));
        uint64_t db_s = 1ULL + (splitmix64(&rng_j) % (r - 1ULL));
        ECPt pt = ec_add_s(ec_mul_s(da, P, &mc), ec_mul_s(db_s, Q, &mc), &mc);
        while (pt.inf) {
            da = 1ULL + (splitmix64(&rng_j) % (r - 1ULL));
            pt = ec_add_s(ec_mul_s(da, P, &mc), ec_mul_s(db_s, Q, &mc), &mc);
        }
        jx[i] = pt.x; jy[i] = pt.y; ja[i] = da; jb[i] = db_s;
    }

    uint64_t rng_w = sw;
    uint64_t wx[W_WALK], wy[W_WALK], wa[W_WALK], wb[W_WALK];
    uint64_t hist[W_WALK][HIST_SZ];
    int last_idx[W_WALK], hlen[W_WALK], hpos[W_WALK];
    uint64_t tlen[W_WALK];
    for (int w = 0; w < W_WALK; w++) {
        uint64_t a0 = 1ULL + (splitmix64(&rng_w) % (r - 1ULL));
        uint64_t b0 = 1ULL + (splitmix64(&rng_w) % (r - 1ULL));
        ECPt pt = ec_add_s(ec_mul_s(a0, P, &mc), ec_mul_s(b0, Q, &mc), &mc);
        while (pt.inf) {
            a0 = 1ULL + (splitmix64(&rng_w) % (r - 1ULL));
            pt = ec_add_s(ec_mul_s(a0, P, &mc), ec_mul_s(b0, Q, &mc), &mc);
        }
        canon_g6(&pt.x, &pt.y, &a0, &b0, &mc);
        wx[w] = pt.x; wy[w] = pt.y; wa[w] = a0; wb[w] = b0;
        hlen[w] = 1; hpos[w] = 0; hist[w][0] = pt.x; tlen[w] = 0; last_idx[w] = 0;
    }

    DPTable dpt;
    dp_init(&dpt, 6);
    uint64_t dp_mask = (db == 0) ? 0ULL : ((1ULL << db) - 1ULL);
    uint64_t trail_cap = 40ULL * (1ULL << db);
    uint64_t max_adds = 100000000ULL;

    uint64_t total_adds = 0, escapes = 0, esc_lag2 = 0, cap_restarts = 0, dp_hits = 0, use_hits = 0;
    uint64_t rec_k = 0;
    int solved = 0;
    uint64_t dx[W_WALK], prod[W_WALK], inv_arr[W_WALK];
    uint64_t spx[W_WALK], spy[W_WALK], sa_arr[W_WALK], sb_arr[W_WALK];
    int slow[W_WALK];

    while (!solved && total_adds < max_adds) {
        for (int w = 0; w < W_WALK; w++) {
            uint64_t rx = wx[w];
            int lim = hlen[w] - 1;
            if (lim > 16) lim = 16;
            int lag = 0;
            int hp = hpos[w];
            const uint64_t *hw = hist[w];
            for (int l = 2; l <= lim; l++) {
                if (hw[(hp - l) & HIST_MASK] == rx) { lag = l; break; }
            }
            int idx = (int)(hash_x(rx) & (uint64_t)jmask);
            if (lag != 0) {
                escapes++;
                if (lag == 2) esc_lag2++;
                if (emode == 0) {
                    idx = (last_idx[w] + 1) & jmask;
                    hlen[w] = 1; hpos[w] = 0; hist[w][0] = rx;
                } else if (emode == 1) {
                    idx = (int)(splitmix64(&rng_w) & (uint64_t)jmask);
                } else if (emode == 2) {
                    int shift = 1 + (int)(hash_x(escapes) % (uint64_t)jm1);
                    idx = (last_idx[w] + shift) & jmask;
                    hlen[w] = 1; hpos[w] = 0; hist[w][0] = rx;
                } else if (emode == 3) {
                    idx = (idx + 1) & jmask;
                } else if (emode == 4) {
                    int shift = 1 + (int)(hash_x2(rx) % (uint64_t)jm1);
                    idx = (idx + shift) & jmask;
                } else if (emode == 5) {
                    int shift = 1 + (int)(hash_x2(rx) % (uint64_t)jm1);
                    idx = (last_idx[w] + shift) & jmask;
                    hlen[w] = 1; hpos[w] = 0; hist[w][0] = rx;
                } else if (emode == 6) {
                    /* Confluent history-avoiding escape: first k>=1 whose canonical next x is not in hist[0..lim] */
                    int h0 = idx;
                    idx = (h0 + 1) & jmask;
                    for (int k = 1; k < jtab; k++) {
                        int ci = (h0 + k) & jmask;
                        ECPt cur = {wx[w], wy[w], 0}, sp = {jx[ci], jy[ci], 0};
                        ECPt res = ec_add_s(cur, sp, &mc);
                        if (res.inf) continue;
                        uint64_t x0 = res.x, cx = x0;
                        if (g_ord == 6) {
                            uint64_t x1 = pm_mul(x0, mc.beta, &mc);
                            uint64_t x2 = pm_mul(x0, mc.beta2, &mc);
                            cx = (x0 <= x1 && x0 <= x2) ? x0 : ((x1 <= x2) ? x1 : x2);
                        }
                        int clash = 0;
                        int clim = (g_Lavoid < lim) ? g_Lavoid : lim;
                        for (int l = 0; l <= clim; l++) {
                            if (hw[(hp - l) & HIST_MASK] == cx) { clash = 1; break; }
                        }
                        if (!clash || k == jm1) { idx = ci; break; }
                    }
                }
            }
            last_idx[w] = idx;
            uint64_t sx = jx[idx];
            spx[w] = sx; spy[w] = jy[idx]; sa_arr[w] = ja[idx]; sb_arr[w] = jb[idx];
            if (rx == sx) { slow[w] = 1; dx[w] = 1; }
            else { slow[w] = 0; dx[w] = pm_sub(sx, rx, p); }
        }

        prod[0] = dx[0];
        for (int w = 1; w < W_WALK; w++) prod[w] = pm_mul(prod[w - 1], dx[w], &mc);
        uint64_t inv_all = pm_inv(prod[W_WALK - 1], &mc);
        for (int w = W_WALK - 1; w >= 1; w--) {
            inv_arr[w] = pm_mul(inv_all, prod[w - 1], &mc);
            inv_all = pm_mul(inv_all, dx[w], &mc);
        }
        inv_arr[0] = inv_all;

        for (int w = 0; w < W_WALK; w++) {
            uint64_t nx, ny, na, nb;
            int restart = 0;
            if (!slow[w]) {
                uint64_t dy = pm_sub(spy[w], wy[w], p);
                uint64_t lm = pm_mul(dy, inv_arr[w], &mc);
                nx = pm_sub(pm_sub(pm_mul(lm, lm, &mc), wx[w], p), spx[w], p);
                ny = pm_sub(pm_mul(lm, pm_sub(wx[w], nx, p), &mc), wy[w], p);
                na = r_add(wa[w], sa_arr[w], r);
                nb = r_add(wb[w], sb_arr[w], r);
            } else {
                ECPt cur = {wx[w], wy[w], 0}, sp = {spx[w], spy[w], 0};
                ECPt res = ec_add_s(cur, sp, &mc);
                if (res.inf) { restart = 1; nx = ny = na = nb = 0; }
                else {
                    nx = res.x; ny = res.y;
                    na = r_add(wa[w], sa_arr[w], r);
                    nb = r_add(wb[w], sb_arr[w], r);
                }
            }
            total_adds++;
            tlen[w]++;
            if (!restart) {
                canon_g6(&nx, &ny, &na, &nb, &mc);
                wx[w] = nx; wy[w] = ny; wa[w] = na; wb[w] = nb;
                int nhp = (hpos[w] + 1) & HIST_MASK;
                hpos[w] = nhp; hist[w][nhp] = nx;
                if (hlen[w] < 17) hlen[w]++;
                if ((nx & dp_mask) == 0ULL) {
                    dp_hits++;
                    uint64_t oa, ob;
                    if (dp_hit(&dpt, nx, na, nb, &oa, &ob)) {
                        if (ob != nb) {
                            uint64_t num = r_sub(oa, na, r);
                            uint64_t den = r_sub(nb, ob, r);
                            rec_k = r_mul(num, mod_pow64(den, r - 2, r), r);
                            solved = 1;
                            break;
                        } else {
                            use_hits++;
                            restart = 1;
                        }
                    } else {
                        tlen[w] = 0;
                    }
                } else if (tlen[w] >= trail_cap) {
                    cap_restarts++;
                    restart = 1;
                }
            }
            if (restart) {
                uint64_t a0 = 1ULL + (splitmix64(&rng_w) % (r - 1ULL));
                uint64_t b0 = 1ULL + (splitmix64(&rng_w) % (r - 1ULL));
                ECPt pt = ec_add_s(ec_mul_s(a0, P, &mc), ec_mul_s(b0, Q, &mc), &mc);
                while (pt.inf) {
                    a0 = 1ULL + (splitmix64(&rng_w) % (r - 1ULL));
                    pt = ec_add_s(ec_mul_s(a0, P, &mc), ec_mul_s(b0, Q, &mc), &mc);
                }
                canon_g6(&pt.x, &pt.y, &a0, &b0, &mc);
                wx[w] = pt.x; wy[w] = pt.y; wa[w] = a0; wb[w] = b0;
                hlen[w] = 1; hpos[w] = 0; hist[w][0] = pt.x; tlen[w] = 0; last_idx[w] = 0;
            }
        }
    }
    uint64_t dp_entries = (uint64_t)dpt.count;
    dp_free(&dpt);
    printf("%d %d %d %d %d %d %d %d %llu %llu %llu %llu %llu %llu %llu %llu\n",
           id, ci, ti, bits, jtab, db, emode, solved,
           (unsigned long long)total_adds,
           (unsigned long long)rec_k,
           (unsigned long long)dp_entries,
           (unsigned long long)dp_hits,
           (unsigned long long)escapes,
           (unsigned long long)esc_lag2,
           (unsigned long long)cap_restarts,
           (unsigned long long)use_hits);
}

int main(int argc, char **argv) {
    if (argc >= 2) g_ord = atoi(argv[1]);
    if (argc >= 3) g_Lavoid = atoi(argv[2]);
    int id, ci, ti, bits, jtab, db, em;
    uint64_t c, p, b, r, px, py, beta, lam, sec, sj, sw;
    while (scanf("%d %d %d %d %d %d %d %llu %llu %llu %llu %llu %llu %llu %llu %llu %llx %llx",
                 &id, &ci, &ti, &bits, &jtab, &db, &em,
                 (unsigned long long *)&c, (unsigned long long *)&p,
                 (unsigned long long *)&b, (unsigned long long *)&r,
                 (unsigned long long *)&px, (unsigned long long *)&py,
                 (unsigned long long *)&beta, (unsigned long long *)&lam,
                 (unsigned long long *)&sec,
                 (unsigned long long *)&sj, (unsigned long long *)&sw) == 18) {
        run_one(id, ci, ti, bits, c, p, b, r, px, py, beta, lam, sec, jtab, db, em, sj, sw);
    }
    return 0;
}
