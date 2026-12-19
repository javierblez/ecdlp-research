/* T-1821 engine: G6 class walk on j=0 curves, fresh-entry lag-2 window law.
 * Adapted (from scratch) from the T-1618 G6 class-walk engine with:
 *  - escape modes: 0 = random-different jump on cycle detect, 1 = index+1
 *  - cycle detection window: shortest lag in 2..12 on canonical x
 *  - per lag-2 event: distance (in walk steps) to the previous escape on the
 *    same walker, histogrammed in 1..40 (bucket 0 = no previous escape yet)
 *  - escapes counted for every detection lag 2..12
 * usage: engine1821 p b r Px Py beta lam trials seed dpbits J escmode
 * Output: one JSON object per instance (paired across arms by seed/trial).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef unsigned long long u64;
typedef unsigned __int128 u128;
typedef long long i64;

static u64 p, r, betam, lam1, lam2;

static inline u64 ad(u64 x, u64 y) { u64 z = x + y; return z >= p ? z - p : z; }
static inline u64 sb(u64 x, u64 y) { return x >= y ? x - y : x + p - y; }
static inline u64 mm(u64 x, u64 y) { return (u64)((u128)x * y % p); }
static inline u64 mr(u64 x, u64 y) { return (u64)((u128)x * y % r); }

static u64 inv64(u64 a) {
    i64 t = 0, nt = 1, rr = (i64)p, nr = (i64)(a % p), tmp, q;
    while (nr) { q = rr / nr; tmp = t - q * nt; t = nt; nt = tmp;
                 tmp = rr - q * nr; rr = nr; nr = tmp; }
    if (t < 0) t += (i64)p;
    return (u64)t;
}
static u64 invr(u64 a) {
    i64 t = 0, nt = 1, rr = (i64)r, nr = (i64)(a % r), tmp, q;
    while (nr) { q = rr / nr; tmp = t - q * nt; t = nt; nt = tmp;
                 tmp = rr - q * nr; rr = nr; nr = tmp; }
    if (t < 0) t += (i64)r;
    return (u64)t;
}

typedef struct { u64 x, y; int inf; } pt;
static const pt PINF = {0, 0, 1};

static pt padd(pt A, pt C) {
    if (A.inf) return C;
    if (C.inf) return A;
    pt R;
    if (A.x == C.x) {
        if (ad(A.y, C.y) == 0) { return PINF; }
        u64 x2 = mm(A.x, A.x);
        u64 l = mm(ad(ad(x2, x2), x2), inv64(ad(A.y, A.y)));
        R.x = sb(sb(mm(l, l), A.x), C.x);
        R.y = sb(mm(l, sb(A.x, R.x)), A.y);
        R.inf = 0;
        return R;
    }
    u64 l = mm(sb(C.y, A.y), inv64(sb(C.x, A.x)));
    R.x = sb(sb(mm(l, l), A.x), C.x);
    R.y = sb(mm(l, sb(A.x, R.x)), A.y);
    R.inf = 0;
    return R;
}
static pt pmul(u64 k, pt P) {
    pt R = PINF;
    while (k) {
        if (k & 1) R = padd(R, P);
        P = padd(P, P);
        k >>= 1;
    }
    return R;
}

static void canonpt(u64 *x, u64 *y, u64 *a, u64 *b) {
    u64 x1 = mm(*x, betam), x2 = mm(x1, betam);
    u64 bx = *x; int i = 0;
    if (x1 < bx) { bx = x1; i = 1; }
    if (x2 < bx) { bx = x2; i = 2; }
    u64 u = (i == 0) ? 1 : (i == 1 ? lam1 : lam2);
    u64 ny = *y ? p - *y : 0;
    int f = 0;
    if (ny < *y) { *y = ny; f = 1; }
    if (f) u = (r - u) % r;
    *x = bx;
    *a = mr(*a, u);
    *b = mr(*b, u);
}

static u64 sm_s;
static u64 splitmix(void) {
    u64 z = (sm_s += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}
static u64 mix64(u64 x) {
    x ^= x >> 33; x *= 0xFF51AFD7ED558D5DULL; x ^= x >> 33;
    x *= 0xC4CEB9FE1A85EC53ULL; x ^= x >> 33;
    return x ^ (x >> 33);
}

#define WALK 16      /* per-walker window for distances and lag detection */
#define MAXLAG 12
#define DH 41        /* distance histogram: 0 = no prior escape, 1..40, cap */

typedef struct { u64 x, y, a, b; } ent;

int main(int argc, char **argv) {
    if (argc < 13) { fprintf(stderr, "usage: p b r Px Py beta lam trials seed dpbits J escmode\n"); return 1; }
    p = strtoull(argv[1], 0, 10);
    u64 bcur = strtoull(argv[2], 0, 10);
    r = strtoull(argv[3], 0, 10);
    u64 Px = strtoull(argv[4], 0, 10), Py = strtoull(argv[5], 0, 10);
    u64 beta = strtoull(argv[6], 0, 10), lam = strtoull(argv[7], 0, 10);
    int trials = atoi(argv[8]);
    u64 seed = strtoull(argv[9], 0, 10);
    int dpbits = atoi(argv[10]);
    u64 NJ = strtoull(argv[11], 0, 10);
    int escmode = atoi(argv[12]);
    (void)bcur;
    if (NJ > WALK * 64) { fprintf(stderr, "J too large\n"); return 1; }
    betam = beta;
    lam1 = lam % r; lam2 = mr(lam1, lam1);
    const int W = 16;
    u64 dpm = ((u64)1 << dpbits) - 1;
    double sq = sqrt((double)r / 6.0);
    u64 cap = (u64)(30.0 * sq) + 4096;
    u64 maxlen = 8ULL << dpbits;
    u64 tab_cap = 1ULL << 22;

    pt P = {Px, Py, 0}, Q;
    u64 *ca = malloc(NJ * sizeof(u64)), *cb = malloc(NJ * sizeof(u64));
    pt *Jp = malloc(NJ * sizeof(pt));
    pt X[16]; u64 Aa[16], Bs[16], steps[16], cres[16], sincEsc[16];
    u64 hist[16][WALK]; int hn[16]; int ovr[16];
    ent *tab = malloc(tab_cap * sizeof(ent));
    unsigned char *used = malloc(tab_cap);

    for (int t = 0; t < trials; t++) {
        sm_s = (seed ^ (0xD1B54A32D192ED03ULL * (u64)(t + 1))) + 0x9E3779B97F4A7C15ULL;
        u64 n = 1 + splitmix() % (r - 1);
        Q = pmul(n, P);
        for (u64 j = 0; j < NJ; j++) {
            ca[j] = 1 + splitmix() % (r - 1);
            cb[j] = 1 + splitmix() % (r - 1);
            Jp[j] = padd(pmul(ca[j], P), pmul(cb[j], Q));
        }
        u64 rng_s = (seed * 1000003ULL + (u64)t + 1) * 0x9E3779B97F4A7C15ULL + 12345;
        #define XRND() (rng_s ^= rng_s << 13, rng_s ^= rng_s >> 7, rng_s ^= rng_s << 17)
        u64 additions = 0, restarts = 0;
        u64 lag2 = 0, esc = 0, lag3 = 0, lag4 = 0, lag5 = 0, lag6 = 0;
        u64 dh[DH]; memset(dh, 0, sizeof(dh));
        static const int WS[8] = {1,2,3,4,6,8,12,16};
        u64 elig[8]; memset(elig, 0, sizeof(elig));
        u64 eage[18]; memset(eage, 0, sizeof(eage)); /* T-1934: steps by age-since-escape; [0]=pre-first-escape, [1..17]=post-increment age buckets */
        u64 solved = 0, nfound = 0, tabsize = 0;
        memset(used, 0, tab_cap);
        for (int i = 0; i < W; i++) {
            Aa[i] = 1 + XRND() % (r - 1); Bs[i] = 1 + XRND() % (r - 1);
            pt R = padd(pmul(Aa[i], P), pmul(Bs[i], Q));
            if (!R.inf) canonpt(&R.x, &R.y, &Aa[i], &Bs[i]);
            X[i] = R; steps[i] = 0; sincEsc[i] = (u64)-1;
            hn[i] = 0; ovr[i] = -1; cres[i] = 0;
        }
        u64 num[16], prefix[17], jsel[16];
        int skip[16];
        while (!solved && additions < cap) {
            prefix[0] = 1;
            for (int i = 0; i < W; i++) {
                u64 j = ovr[i] >= 0 ? (u64)ovr[i] : (u64)(mix64(X[i].x) % NJ);
                ovr[i] = -1;
                jsel[i] = j;
                skip[i] = 0;
                u64 dx = sb(Jp[j].x, X[i].x);
                if (X[i].inf || dx == 0) {
                    cres[i]++;
                    Aa[i] = 1 + XRND() % (r - 1); Bs[i] = 1 + XRND() % (r - 1);
                    pt R = padd(pmul(Aa[i], P), pmul(Bs[i], Q));
                    if (!R.inf) canonpt(&R.x, &R.y, &Aa[i], &Bs[i]);
                    X[i] = R; steps[i] = 0; hn[i] = 0; sincEsc[i] = (u64)-1;
                    restarts++;
                    skip[i] = 1;
                    num[i] = 1;
                    prefix[i + 1] = prefix[i];
                    additions++;
                    continue;
                }
                num[i] = dx;
                prefix[i + 1] = mm(prefix[i], dx);
                additions++;
            }
            u64 invall = inv64(prefix[W]);
            for (int i = W - 1; i >= 0; i--) {
                if (skip[i]) continue;
                u64 invdx = mm(invall, prefix[i]);
                invall = mm(invall, num[i]);
                u64 j = jsel[i];
                u64 l = mm(sb(Jp[j].y, X[i].y), invdx);
                u64 x3 = sb(sb(mm(l, l), X[i].x), Jp[j].x);
                u64 y3 = sb(mm(l, sb(X[i].x, x3)), X[i].y);
                u64 na = (Aa[i] + ca[j]) % r;
                u64 nb = (Bs[i] + cb[j]) % r;
                canonpt(&x3, &y3, &na, &nb);
                for (int q = WALK - 1; q >= 1; q--) hist[i][q] = hist[i][q - 1];
                if (hn[i] < WALK) hn[i]++;
                hist[i][0] = X[i].x;
                X[i].x = x3; X[i].y = y3; X[i].inf = 0;
                Aa[i] = na; Bs[i] = nb; steps[i]++;
                if (sincEsc[i] != (u64)-1) sincEsc[i]++;
                /* T-1934: bucket post-increment age: 0 = no prior escape, 1..17 = age 0..16, 17+ = older */
                if (sincEsc[i] == (u64)-1) eage[0]++;
                else if (sincEsc[i] <= 16) eage[sincEsc[i] + 1]++;
                else eage[17]++;
                for (int q = 0; q < 8; q++)
                    if (sincEsc[i] == (u64)-1 || sincEsc[i] > (u64)WS[q]) elig[q]++;
                if ((x3 & dpm) == 0) {
                    u64 h = (u64)(mix64(x3) & (tab_cap - 1));
                    int found = 0;
                    while (used[h]) {
                        if (tab[h].x == x3 && tab[h].y == y3) { found = 1; break; }
                        h = (h + 1) & (tab_cap - 1);
                    }
                    if (found) {
                        u64 da = (tab[h].a + r - na) % r;
                        u64 db = (nb + r - tab[h].b) % r;
                        if (db != 0) {
                            u64 cand = mr(da, invr(db));
                            pt chk = pmul(cand, P);
                            if (!chk.inf && chk.x == Q.x && chk.y == Q.y) {
                                solved = 1; nfound = cand; break;
                            }
                        }
                        cres[i]++;
                        Aa[i] = 1 + XRND() % (r - 1); Bs[i] = 1 + XRND() % (r - 1);
                        pt R = padd(pmul(Aa[i], P), pmul(Bs[i], Q));
                        if (!R.inf) canonpt(&R.x, &R.y, &Aa[i], &Bs[i]);
                        X[i] = R; steps[i] = 0; hn[i] = 0; sincEsc[i] = (u64)-1;
                        restarts++;
                        continue;
                    }
                    tab[h].x = x3; tab[h].y = y3; tab[h].a = na; tab[h].b = nb;
                    used[h] = 1; tabsize++;
                    steps[i] = 0; hn[i] = 0;
                } else {
                    int k = 0;
                    for (int kk = 2; kk <= MAXLAG; kk++) {
                        if (kk <= hn[i] && hist[i][kk - 1] == x3) { k = kk; break; }
                    }
                    if (k) {
                        if (k == 2) {
                            lag2++;
                            u64 d = sincEsc[i];
                            dh[d == (u64)-1 ? 0 : (d > 40 ? 40 : d)]++;
                            /* d = steps since previous escape, counting the
                               detecting step: escape at step t, event at t+1
                               gives d = 1 (immediately after the escape). */
                        }
                        else if (k == 3) lag3++;
                        else if (k == 4) lag4++;
                        else if (k == 5) lag5++;
                        else if (k == 6) lag6++;
                        esc++;
                        sincEsc[i] = 0;
                        if (escmode == 0) {
                            u64 j2 = mix64(x3 ^ (rng_s += 0x9E3779B97F4A7C15ULL)) % (NJ - 1);
                            if (j2 >= j) j2++;
                            ovr[i] = (int)j2;
                        } else {
                            ovr[i] = (int)((j + 1) % NJ);
                        }
                        hn[i] = 0; steps[i] = 0;
                    } else if (steps[i] > maxlen) {
                        cres[i]++;
                        Aa[i] = 1 + XRND() % (r - 1); Bs[i] = 1 + XRND() % (r - 1);
                        pt R = padd(pmul(Aa[i], P), pmul(Bs[i], Q));
                        if (!R.inf) canonpt(&R.x, &R.y, &Aa[i], &Bs[i]);
                        X[i] = R; steps[i] = 0; hn[i] = 0; sincEsc[i] = (u64)-1;
                        restarts++;
                    }
                }
            }
        }
        pt chk = pmul(nfound, P);
        int ok = solved && !chk.inf && nfound == n && chk.x == Q.x && chk.y == Q.y;
        printf("{\"i\":%d,\"n\":%llu,\"found\":%llu,\"ok\":%d,\"adds\":%llu,\"restarts\":%llu,"
               "\"lag2\":%llu,\"lag3\":%llu,\"lag4\":%llu,\"lag5\":%llu,\"lag6\":%llu,\"esc\":%llu,"
               "\"elig\":[%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu],\"dh\":[",
               t, n, nfound, ok, additions, restarts, lag2, lag3, lag4, lag5, lag6, esc,
               elig[0],elig[1],elig[2],elig[3],elig[4],elig[5],elig[6],elig[7]);
        for (int q = 0; q < DH; q++) printf("%llu%s", dh[q], q + 1 < DH ? "," : "");
        printf("],\"eage\":[%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu]}\n",
               eage[0],eage[1],eage[2],eage[3],eage[4],eage[5],eage[6],eage[7],eage[8],eage[9],eage[10],eage[11],eage[12],eage[13],eage[14],eage[15],eage[16],eage[17]);
        fflush(stdout);
    }
    free(ca); free(cb); free(Jp); free(tab); free(used);
    return 0;
}
