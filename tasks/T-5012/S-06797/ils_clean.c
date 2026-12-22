/* Clean-room iterated local search for T-5012.
 * The search rules follow the published T-3981 harness description:
 * Bose-Chowla q=64 starter, 48 peak-scored proposals, 4 exact evaluations,
 * kick after 3 fruitless rounds, restart from the best set after 20 kicks.
 */
#define _GNU_SOURCE
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t u64;
typedef uint32_t u32;

#define TOP_T 16
#define K_FRUITLESS 3
#define KICKS_BEFORE_RESTART 20
#define REPAIR_GUARD 400

static int R, M, nS;
static double *Wr, *Wi, *Lr, *Li;
static u32 *dc, *S, *Sbest, *hit, *hit2, *Tlist, *ca, *cx;
static int64_t *Dlist;
static unsigned char *inS;
static int dirty, ncand;
static u64 rngstate;

static inline u64 rnd(void) {
    u64 x = rngstate;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    rngstate = x;
    return x * UINT64_C(2685821657736338715);
}
static inline u32 rnd_below(u32 n) { return (u32)(rnd() % n); }

static int e64[126], l64[64], cc;
static int gmul(int a, int b) { return (a && b) ? e64[l64[a] + l64[b]] : 0; }
static int gsqr(int a) { return a ? e64[(2 * l64[a]) % 63] : 0; }
typedef struct { int h, l; } g2;
static g2 g2mul(g2 a, g2 b) {
    int hh = gmul(a.h, b.h);
    g2 r;
    r.h = hh ^ gmul(a.h, b.l) ^ gmul(a.l, b.h);
    r.l = gmul(a.l, b.l) ^ gmul(cc, hh);
    return r;
}
static g2 g2pow(g2 a, int e) {
    g2 r = {0, 1};
    while (e) {
        if (e & 1) r = g2mul(r, a);
        a = g2mul(a, a);
        e >>= 1;
    }
    return r;
}
static int g2is1(g2 a) { return a.h == 0 && a.l == 1; }

static int bose_chowla64(u32 *marks) {
    int x = 1, i;
    for (i = 0; i < 63; i++) {
        e64[i] = x;
        l64[x] = i;
        x <<= 1;
        if (x & 64) x ^= 0x43;
    }
    for (i = 63; i < 126; i++) e64[i] = e64[i - 63];
    for (cc = 1; cc < 64; cc++) {
        int t = cc, s = cc, j;
        for (j = 0; j < 5; j++) { s = gsqr(s); t ^= s; }
        if (t == 1) break;
    }
    g2 theta = {1, 0};
    for (int l = 1; l < 64; l++) {
        int ok = 1, pr[4] = {3, 5, 7, 13};
        g2 cand = {1, l};
        for (int j = 0; j < 4; j++) if (g2is1(g2pow(cand, 4095 / pr[j]))) ok = 0;
        if (ok) { theta = cand; break; }
    }
    g2 alpha = g2pow(theta, 63), y = {0, 1};
    int n = 0;
    for (int a = 0; a < 4095; a++) {
        if (y.h == alpha.h) marks[n++] = a;
        y = g2mul(y, theta);
    }
    return n;
}

static void L_update(u32 a, double sign) {
    for (u32 k = 1; k <= ((u32)R - 1) / 2; k++) {
        u32 j = (u32)(((u64)k * a) % R);
        Lr[k] += sign * Wr[j];
        Li[k] += sign * Wi[j];
        Lr[R - k] += sign * Wr[j];
        Li[R - k] -= sign * Wi[j];
    }
}
static void dc_of(u32 a, int delta) {
    for (int i = 0; i < nS; i++) {
        u32 b = S[i];
        if (b == a) continue;
        dc[(a - b + R) % R] += delta;
        dc[(b - a + R) % R] += delta;
    }
}
static void add_elem(u32 x) { S[nS++] = x; inS[x] = 1; L_update(x, 1.0); dc_of(x, 1); dirty = 1; }
static void remove_elem(u32 x) {
    dc_of(x, -1);
    L_update(x, -1.0);
    inS[x] = 0;
    for (int i = 0; i < nS; i++) if (S[i] == x) { S[i] = S[--nS]; break; }
    dirty = 1;
}
static inline double current_M(void) {
    double best = 0.0;
    for (u32 k = 1; k <= ((u32)R - 1) / 2; k++) {
        double v = Lr[k] * Lr[k] + Li[k] * Li[k];
        if (v > best) best = v;
    }
    return sqrt(best) / M;
}
static inline double eval_swap(u32 a, u32 ap) {
    double best = 0.0;
    for (u32 k = 1; k <= ((u32)R - 1) / 2; k++) {
        u32 j1 = (u32)(((u64)k * a) % R), j2 = (u32)(((u64)k * ap) % R);
        double re = Lr[k] + Wr[j2] - Wr[j1], im = Li[k] + Wi[j2] - Wi[j1];
        double v = re * re + im * im;
        if (v > best) best = v;
    }
    return sqrt(best) / M;
}
static int is_sidon(void) {
    for (u32 x = 0; x < (u32)R; x++) if (dc[x] > 1) return 0;
    return 1;
}
static void top_peaks(u32 *peaks, double *pval, int T) {
    int cnt = 0;
    for (u32 k = 1; k <= ((u32)R - 1) / 2; k++) {
        double v = Lr[k] * Lr[k] + Li[k] * Li[k];
        if (cnt < T || v > pval[T - 1]) {
            int i = cnt < T ? cnt++ : T - 1;
            peaks[i] = k; pval[i] = v;
            while (i > 0 && pval[i] > pval[i - 1]) {
                u32 t = peaks[i]; peaks[i] = peaks[i - 1]; peaks[i - 1] = t;
                double tv = pval[i]; pval[i] = pval[i - 1]; pval[i - 1] = tv;
                i--;
            }
        }
    }
}
static inline double score_at(u32 a, u32 ap, const u32 *peaks, int T) {
    double best = 0.0;
    for (int t = 0; t < T; t++) {
        u32 k = peaks[t];
        u32 j1 = (u32)(((u64)k * a) % R), j2 = (u32)(((u64)k * ap) % R);
        double re = Lr[k] + Wr[j2] - Wr[j1], im = Li[k] + Wi[j2] - Wi[j1];
        double v = re * re + im * im;
        if (v > best) best = v;
    }
    return best;
}
static u32 rnd_not_in(void) {
    u32 x;
    do { x = rnd_below((u32)R); } while (inS[x]);
    return x;
}

static void collision_counts(int ia) {
    int n = 0;
    for (int i = 0; i < nS; i++) if (i != ia) Tlist[n++] = S[i];
    int nd = 0;
    for (int c = 0; c < n; c++) for (int e = 0; e < n; e++) if (c != e) Dlist[nd++] = (int64_t)Tlist[c] - Tlist[e];
    memset(hit2, 0, (size_t)3 * R * sizeof(u32));
    for (int d = 0; d < nd; d++) {
        int64_t dv = Dlist[d];
        for (int b = 0; b < n; b++) hit2[Tlist[b] + dv + R]++;
    }
    for (u32 x = 0; x < (u32)R; x++) hit[x] = hit2[x] + hit2[x + R] + hit2[x + 2 * R];
    for (int b1 = 0; b1 < n; b1++) for (int b2 = b1 + 1; b2 < n; b2++)
        hit[(u32)((((u64)Tlist[b1] + Tlist[b2]) % R) * ((R + 1) / 2) % R)]++;
}
static void build_neighbourhood(void) {
    ncand = 0;
    for (int ia = 0; ia < nS; ia++) {
        collision_counts(ia);
        u32 a = S[ia];
        for (u32 x = 0; x < (u32)R; x++)
            if (!inS[x] && hit[x] == 0) { ca[ncand] = a; cx[ncand] = x; ncand++; }
    }
    dirty = 0;
}
static int repair(void) {
    if (nS == 0) return 0;
    remove_elem(S[rnd_below((u32)nS)]);
    for (int guard = 0; guard < REPAIR_GUARD && nS < M; guard++) {
        collision_counts(-1);
        u32 minv = UINT32_MAX, cand[8];
        int nc = 0;
        for (u32 x = 0; x < (u32)R; x++) {
            if (inS[x]) continue;
            u32 h = hit[x];
            if (h < minv) { minv = h; nc = 0; }
            if (h == minv && nc < 8) cand[nc++] = x;
        }
        if (!nc) continue;
        u32 x = cand[rnd_below((u32)nc)];
        add_elem(x);
        if (minv > 0) {
            for (int i = 0; i < nS;) {
                u32 b = S[i];
                if (b != x && (dc[(x - b + R) % R] > 1 || dc[(b - x + R) % R] > 1)) remove_elem(b);
                else i++;
            }
        }
    }
    return nS == M && is_sidon();
}
static void save_best(double *mbest) {
    *mbest = current_M();
    memcpy(Sbest, S, (size_t)M * sizeof(u32));
}
static void load_set(const u32 *src) {
    for (int i = 0; i < nS; i++) inS[S[i]] = 0;
    memset(dc, 0, (size_t)R * sizeof(u32));
    memset(Lr, 0, (size_t)R * sizeof(double));
    memset(Li, 0, (size_t)R * sizeof(double));
    nS = 0;
    for (int i = 0; i < M; i++) add_elem(src[i]);
}

int main(int argc, char **argv) {
    u32 marks[128];
    int nmarks = bose_chowla64(marks);
    if (argc > 1 && !strcmp(argv[1], "--ruler")) {
        printf("{\"marks\":%d,\"c\":%d,\"list\":[", nmarks, cc);
        for (int i = 0; i < nmarks; i++) printf("%s%u", i ? "," : "", marks[i]);
        printf("]}\n");
        return 0;
    }
    if (argc < 5) {
        fprintf(stderr, "usage: ils r m arm rep [rounds] [startfile]\n");
        return 2;
    }
    R = atoi(argv[1]); M = atoi(argv[2]);
    int arm = atoi(argv[3]), rep = atoi(argv[4]);
    int rounds = argc > 5 ? atoi(argv[5]) : 3000;
    const char *startfile = argc > 6 ? argv[6] : NULL;
    int P = 48, F = 4;
    if (nmarks != 64) { fprintf(stderr, "ruler has %d marks\n", nmarks); return 1; }
    rngstate = UINT64_C(0x9e3779b97f4a7c15) ^ ((u64)R * 1000003u) ^ ((u64)M * 7919u) ^ ((u64)arm * 131u) ^ (u64)rep;
    for (int i = 0; i < 4; i++) rnd();
    Wr = malloc((size_t)R * sizeof(double)); Wi = malloc((size_t)R * sizeof(double));
    Lr = calloc((size_t)R, sizeof(double)); Li = calloc((size_t)R, sizeof(double));
    dc = calloc((size_t)R, sizeof(u32)); inS = calloc((size_t)R, 1);
    hit = calloc((size_t)R, sizeof(u32)); hit2 = calloc((size_t)3 * R, sizeof(u32));
    Tlist = malloc((size_t)M * sizeof(u32)); Dlist = malloc((size_t)M * M * sizeof(int64_t));
    S = malloc((size_t)M * sizeof(u32)); Sbest = malloc((size_t)M * sizeof(u32));
    ca = malloc((size_t)M * R * sizeof(u32)); cx = malloc((size_t)M * R * sizeof(u32));
    for (u32 j = 0; j < (u32)R; j++) { Wr[j] = cos(2.0 * M_PI * j / R); Wi[j] = sin(2.0 * M_PI * j / R); }
    u32 starter[128];
    int ns = 0;
    if (startfile) {
        FILE *fp = fopen(startfile, "r");
        if (!fp) { perror(startfile); return 1; }
        while (ns < M && fscanf(fp, "%u", &starter[ns]) == 1) ns++;
        fclose(fp);
    } else {
        for (int i = 0; i < 64; i++) if (M == 64 || i % 4 != 3) starter[ns++] = marks[i] % (u32)R;
    }
    if (ns != M) { fprintf(stderr, "starter has %d marks\n", ns); return 1; }
    nS = 0;
    for (int i = 0; i < M; i++) add_elem(starter[i]);
    if (arm == 1 && !is_sidon()) { fprintf(stderr, "starter is not Sidon mod %d\n", R); return 1; }
    double m_start = current_M(), mbest = m_start, mcur = m_start;
    save_best(&mbest);
    int improvements = 0, kicks = 0, restarts = 0, frozen_rounds = 0, since_best = 0, repairs_ok = 0, repairs_fail = 0;
    long long nb_sum = 0; int nb_count = 0, nb_start = -1;
    u32 peaks[TOP_T], cand_a[64], cand_ap[64];
    double pval[TOP_T], cscore[64];
    for (int round = 0; round < rounds; round++) {
        top_peaks(peaks, pval, TOP_T);
        int nc = 0;
        if (arm == 1) {
            if (dirty) { build_neighbourhood(); nb_sum += ncand; nb_count++; if (nb_start < 0) nb_start = ncand; }
            for (int t = 0; t < P && ncand > 0; t++) {
                int i = (int)rnd_below((u32)ncand);
                double sc = score_at(ca[i], cx[i], peaks, TOP_T);
                if (nc < F) { cand_a[nc] = ca[i]; cand_ap[nc] = cx[i]; cscore[nc] = sc; nc++; }
                else {
                    int worst = 0;
                    for (int j = 1; j < F; j++) if (cscore[j] > cscore[worst]) worst = j;
                    if (sc < cscore[worst]) { cand_a[worst] = ca[i]; cand_ap[worst] = cx[i]; cscore[worst] = sc; }
                }
            }
        } else {
            for (int t = 0; t < P; t++) {
                u32 a = S[rnd_below((u32)nS)], ap = rnd_not_in();
                double sc = score_at(a, ap, peaks, TOP_T);
                if (nc < F) { cand_a[nc] = a; cand_ap[nc] = ap; cscore[nc] = sc; nc++; }
                else {
                    int worst = 0;
                    for (int j = 1; j < F; j++) if (cscore[j] > cscore[worst]) worst = j;
                    if (sc < cscore[worst]) { cand_a[worst] = a; cand_ap[worst] = ap; cscore[worst] = sc; }
                }
            }
        }
        int accepted = 0;
        if (nc > 0) {
            double bestv = 1e9; int bi = -1;
            for (int i = 0; i < nc; i++) {
                double v = eval_swap(cand_a[i], cand_ap[i]);
                if (v < bestv) { bestv = v; bi = i; }
            }
            if (bestv < mcur - 1e-15) {
                remove_elem(cand_a[bi]);
                add_elem(cand_ap[bi]);
                mcur = bestv; improvements++; accepted = 1;
            }
        } else {
            frozen_rounds++;
        }
        if (accepted) {
            if (mcur < mbest - 1e-15) { save_best(&mbest); since_best = 0; }
            continue;
        }
        since_best++;
        if (since_best % K_FRUITLESS == 0) {
            kicks++;
            if (arm == 1) {
                if (ncand > 0) {
                    int i = (int)rnd_below((u32)ncand);
                    remove_elem(ca[i]); add_elem(cx[i]);
                } else {
                    if (repair()) repairs_ok++; else { repairs_fail++; load_set(Sbest); restarts++; }
                }
            } else {
                u32 a = S[rnd_below((u32)nS)], ap = rnd_not_in();
                remove_elem(a); add_elem(ap);
            }
            mcur = current_M();
            if (mcur < mbest - 1e-15) { save_best(&mbest); since_best = 0; }
        }
        if (since_best >= K_FRUITLESS * KICKS_BEFORE_RESTART) { load_set(Sbest); mcur = mbest; restarts++; since_best = 0; }
    }
    if (arm == 1 && !is_sidon()) { fprintf(stderr, "final set is not Sidon\n"); return 1; }
    load_set(Sbest);
    double mfinal = current_M();
    printf("{\"r\":%d,\"m\":%d,\"arm\":%d,\"rep\":%d,\"rounds\":%d,\"M_start\":%.10f,\"M_best\":%.10f,"
           "\"improvements\":%d,\"kicks\":%d,\"restarts\":%d,\"frozen_rounds\":%d,\"sidon\":%d,"
           "\"neighbourhood_start\":%d,\"neighbourhood_mean\":%.1f,\"repairs_ok\":%d,\"repairs_fail\":%d,\"best_set\":[",
           R, M, arm, rep, rounds, m_start, mbest, improvements, kicks, restarts, frozen_rounds, is_sidon(),
           nb_start, nb_count ? (double)nb_sum / nb_count : 0.0, repairs_ok, repairs_fail);
    for (int i = 0; i < M; i++) printf("%s%u", i ? "," : "", Sbest[i]);
    printf("],\"M_recomputed\":%.10f}\n", mfinal);
    return 0;
}
