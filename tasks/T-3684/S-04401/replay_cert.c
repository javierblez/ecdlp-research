/* Independent G2 J=16 replay + full-state cycle certificates for T-3684. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 u128;

typedef struct { uint64_t p, r, c44, mask44, a, b, half_p; } Ctx;
typedef struct { uint64_t x, y; int inf; } Pt;

static inline uint64_t splitmix64(uint64_t *state) {
    uint64_t z = (*state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static inline uint64_t hash_x(uint64_t z) {
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static inline uint64_t pm_red(u128 x, const Ctx *C) {
    uint64_t s = ((uint64_t)x & C->mask44) + (uint64_t)(x >> 44) * C->c44;
    uint64_t s2 = (s & C->mask44) + (s >> 44) * C->c44;
    if (s2 >= C->p) s2 -= C->p;
    if (s2 >= C->p) s2 -= C->p;
    return s2;
}
static inline uint64_t pm_mul(uint64_t a, uint64_t b, const Ctx *C) { return pm_red((u128)a * b, C); }
static inline uint64_t pm_add(uint64_t a, uint64_t b, const Ctx *C) { uint64_t s = a + b; return s >= C->p ? s - C->p : s; }
static inline uint64_t pm_sub(uint64_t a, uint64_t b, const Ctx *C) { return a >= b ? a - b : a + C->p - b; }
static uint64_t mod_pow(uint64_t base, uint64_t exp, uint64_t mod) {
    uint64_t res = 1 % mod; base %= mod;
    while (exp) { if (exp & 1) res = (uint64_t)(((u128)res * base) % mod);
        base = (uint64_t)(((u128)base * base) % mod); exp >>= 1; }
    return res;
}
static inline uint64_t pm_inv(uint64_t a, const Ctx *C) { return mod_pow(a, C->p - 2, C->p); }
static inline uint64_t r_add(uint64_t a, uint64_t b, const Ctx *C) { uint64_t s = a + b; return s >= C->r ? s - C->r : s; }
static inline uint64_t r_sub(uint64_t a, uint64_t b, const Ctx *C) { return a >= b ? a - b : a + C->r - b; }
static inline uint64_t r_neg(uint64_t a, const Ctx *C) { return a == 0 ? 0 : C->r - a; }
static inline uint64_t r_mul(uint64_t a, uint64_t b, const Ctx *C) { return (uint64_t)(((u128)a * b) % C->r); }

static Pt ec_add(Pt P, Pt Q, const Ctx *C) {
    if (P.inf) return Q; if (Q.inf) return P;
    uint64_t lam;
    if (P.x == Q.x) {
        if (pm_add(P.y, Q.y, C) == 0) { Pt O = {0,0,1}; return O; }
        uint64_t x2 = pm_mul(P.x, P.x, C);
        uint64_t num = pm_add(pm_add(x2, x2, C), x2, C);
        lam = pm_mul(num, pm_inv(pm_add(P.y, P.y, C), C), C);
    } else {
        lam = pm_mul(pm_sub(Q.y, P.y, C), pm_inv(pm_sub(Q.x, P.x, C), C), C);
    }
    uint64_t x3 = pm_sub(pm_sub(pm_mul(lam, lam, C), P.x, C), Q.x, C);
    uint64_t y3 = pm_sub(pm_mul(lam, pm_sub(P.x, x3, C), C), P.y, C);
    Pt R = {x3, y3, 0}; return R;
}
static Pt ec_mul(uint64_t k, Pt P, const Ctx *C) {
    k %= C->r; Pt res = {0,0,1}, cur = P;
    while (k) { if (k & 1) res = ec_add(res, cur, C); cur = ec_add(cur, cur, C); k >>= 1; }
    return res;
}

#define WALKERS 64
#define MAXJ 16
#define MAXPREV 16

typedef struct {
    uint64_t x, y;
    uint64_t prev[MAXPREV]; /* prev[0]=lag1, prev[k]=lag(k+1) */
    int nprev; /* min(hlen-1,16) */
} State;

static void push_prev(State *T, State S) {
    T->prev[0] = S.x;
    for (int k = 1; k < MAXPREV; k++) T->prev[k] = S.prev[k-1];
    T->nprev = S.nprev < MAXPREV ? S.nprev + 1 : MAXPREV;
}

static int state_eq(const State *A, const State *B) {
    if (A->x != B->x || A->y != B->y || A->nprev != B->nprev) return 0;
    for (int i = 0; i < A->nprev; i++) if (A->prev[i] != B->prev[i]) return 0;
    return 1;
}
static uint64_t state_hash(const State *S) {
    uint64_t h = 0x9e3779b97f4a7c15ULL;
    h ^= hash_x(S->x); h = (h << 13) | (h >> 51);
    h ^= hash_x(S->y + 0x123456789ULL); h = (h << 13) | (h >> 51);
    h ^= (uint64_t)S->nprev * 0xbf58476d1ce4e5b9ULL;
    for (int i = 0; i < S->nprev; i++) { h ^= hash_x(S->prev[i] + (uint64_t)i); h = (h << 17) | (h >> 47); }
    return h;
}

typedef struct {
    int jtab, L;
    uint64_t c, p, r, a, b, px, py, sec, sj, sw;
    const char *name;
} JobSpec;

typedef struct {
    int job_id, cap_index, walker;
    uint64_t cap_global_adds, trail_start_wsteps, trail_length;
    State trail_start;
    State cap_state;
    uint64_t trail_start_a, trail_start_b, cap_a, cap_b;
    uint64_t mu, lambda, repeat_step, first_repeat;
    uint64_t dp_hits;
    uint64_t repeat_state_x, repeat_state_y;
    uint64_t repeat_state_prev[MAXPREV];
    int repeat_nprev;
    int has_repeat;
} CapCert;

typedef struct {
    const JobSpec *J;
    uint64_t jx[MAXJ], jy[MAXJ], ja[MAXJ], jb[MAXJ];
    uint64_t qx, qy;
    int has_jumps;
} RunCtx;

typedef struct { uint64_t key, a, b; } DPE;
static DPE *dptab; static size_t dpmask;

static int dp_hit(uint64_t cx, uint64_t a, uint64_t b, uint64_t *oa, uint64_t *ob) {
    uint64_t key = cx + 1;
    size_t pos = (size_t)(((key * 0x9e3779b97f4a7c15ULL) >> 32) & dpmask);
    while (dptab[pos].key) {
        if (dptab[pos].key == key) { *oa = dptab[pos].a; *ob = dptab[pos].b; return 1; }
        pos = (pos + 1) & dpmask;
    }
    dptab[pos].key = key; dptab[pos].a = a; dptab[pos].b = b; return 0;
}

static const JobSpec JOBS[2] = {
    {16, 1, 723ULL, 17592186043693ULL, 17592182058709ULL, 0, 6, 1, 7093479780314ULL,
     5829676688488ULL, 1802049251077348496ULL, 9298378798305421108ULL, "A_L1"},
    {16, 4, 2553ULL, 17592186041863ULL, 17592187710739ULL, 0, 10, 2, 8324745800869ULL,
     4495259220779ULL, 2391276031760234846ULL, 47583703755502495ULL, "B_L4"}
};

typedef struct {
    uint64_t solved, adds, rk, esc, lag2, caps, dp_hits;
    int ncap;
    uint64_t trail_caps;
} JobSum;

static void build_jumps(RunCtx *RC, const Ctx *C) {
    const JobSpec *J = RC->J;
    uint64_t rngj = J->sj;
    Pt P = {J->px, J->py, 0};
    Pt Q = ec_mul(J->sec, P, C);
    for (int i = 0; i < J->jtab; i++) {
        uint64_t da = 1 + splitmix64(&rngj) % (C->r - 1);
        uint64_t db = 1 + splitmix64(&rngj) % (C->r - 1);
        Pt t = ec_add(ec_mul(da, P, C), ec_mul(db, Q, C), C);
        while (t.inf) {
            da = 1 + splitmix64(&rngj) % (C->r - 1);
            t = ec_add(ec_mul(da, P, C), ec_mul(db, Q, C), C);
        }
        RC->jx[i] = t.x; RC->jy[i] = t.y; RC->ja[i] = da; RC->jb[i] = db;
    }
    RC->has_jumps = 1;
}

/* Single deterministic transition matching rho_confluent.c G2 L protocol. */
static State step_one(State S, const RunCtx *RC, const Ctx *C, int *is_inf, int *was_dp) {
    const JobSpec *J = RC->J;
    int jmask = J->jtab - 1;
    int L = J->L;
    uint64_t rx = S.x;
    int lim = S.nprev;
    int lag = 0;
    for (int l = 2; l <= lim; l++) {
        if (S.prev[l-1] == rx) { lag = l; break; }
    }
    int idx = (int)(hash_x(rx) & (uint64_t)jmask);
    if (lag) {
        int h0 = idx;
        idx = (h0 + 1) & jmask;
        for (int k = 1; k < J->jtab; k++) {
            int ci = (h0 + k) & jmask;
            Pt res = ec_add((Pt){S.x, S.y, 0}, (Pt){RC->jx[ci], RC->jy[ci], 0}, C);
            if (res.inf) continue;
            uint64_t cx = res.x;
            int clash = 0;
            int clim = L < lim ? L : lim;
            for (int l = 0; l <= clim; l++) {
                uint64_t hx = (l == 0) ? rx : S.prev[l-1];
                if (hx == cx) { clash = 1; break; }
            }
            if (!clash || k == J->jtab - 1) { idx = ci; break; }
        }
    }
    Pt res = ec_add((Pt){S.x, S.y, 0}, (Pt){RC->jx[idx], RC->jy[idx], 0}, C);
    if (res.inf) { *is_inf = 1; State Z; memset(&Z, 0, sizeof(Z)); return Z; }
    *is_inf = 0;
    State T; memset(&T, 0, sizeof(T));
    T.x = res.x; T.y = res.y > C->half_p ? C->p - res.y : res.y;
    push_prev(&T, S);
    *was_dp = ((T.x & 4095ULL) == 0);
    return T;
}

static void cycle_certify(CapCert *ev, const RunCtx *RC, const Ctx *C) {
    /* Open-addressed state table for first full-state repeat detection. */
    const size_t TSIZE = 1u << 20;
    const size_t TMASK = TSIZE - 1;
    State *tabS = (State *)calloc(TSIZE, sizeof(State));
    size_t *tabStep = (size_t *)malloc(TSIZE * sizeof(size_t));
    unsigned char *used = (unsigned char *)calloc(TSIZE, 1);
    State S = ev->trail_start;
    uint64_t dp_hits = 0;
    ev->has_repeat = 0; ev->mu = ev->lambda = ev->repeat_step = 0;
    for (uint64_t t = 0; t <= ev->trail_length; t++) {
        uint64_t h = state_hash(&S);
        size_t pos = (size_t)(h & TMASK);
        int found = 0; size_t found_step = 0;
        while (used[pos]) {
            if (state_eq(&tabS[pos], &S)) { found = 1; found_step = tabStep[pos]; break; }
            pos = (pos + 1) & TMASK;
        }
        if (found) {
            ev->has_repeat = 1;
            ev->mu = found_step;
            ev->lambda = t - found_step;
            ev->repeat_step = t;
            ev->first_repeat = t;
            ev->repeat_state_x = S.x;
            ev->repeat_state_y = S.y;
            ev->repeat_nprev = S.nprev;
            for (int i = 0; i < MAXPREV; i++) ev->repeat_state_prev[i] = S.prev[i];
            break;
        }
        used[pos] = 1; tabS[pos] = S; tabStep[pos] = (size_t)t;
        if (t == ev->trail_length) break;
        int is_inf = 0, was_dp = 0;
        State T = step_one(S, RC, C, &is_inf, &was_dp);
        if (is_inf) { /* cap trail should not hit infinity */ ev->has_repeat = 0; break; }
        if (was_dp) dp_hits++;
        S = T;
    }
    ev->dp_hits = dp_hits;
    free(tabS); free(tabStep); free(used);
}

static void run_job(int job_id, RunCtx *RC, JobSum *JS, CapCert *certs, int *ncap_out) {
    const JobSpec *J = &JOBS[job_id];
    Ctx C; memset(&C, 0, sizeof(C));
    C.c44 = J->c; C.mask44 = (1ULL << 44) - 1ULL; C.p = J->p; C.r = J->r;
    C.a = J->a; C.b = J->b; C.half_p = C.p >> 1;
    RC->J = J; build_jumps(RC, &C);
    Pt P = {J->px, J->py, 0};
    Pt Q = ec_mul(J->sec, P, &C);
    RC->qx = Q.x; RC->qy = Q.y;
    uint64_t rngw = J->sw;
    State W[WALKERS]; uint64_t wa[WALKERS], wb[WALKERS];
    uint64_t tlen[WALKERS], trail_start_wsteps[WALKERS], walker_steps[WALKERS];
    State trail_start_state[WALKERS]; uint64_t trail_start_a[WALKERS], trail_start_b[WALKERS];
    memset(W, 0, sizeof(W)); memset(wa, 0, sizeof(wa)); memset(wb, 0, sizeof(wb));
    for (int w = 0; w < WALKERS; w++) {
        uint64_t a0 = 1 + splitmix64(&rngw) % (C.r - 1);
        uint64_t b0 = 1 + splitmix64(&rngw) % (C.r - 1);
        Pt t = ec_add(ec_mul(a0, P, &C), ec_mul(b0, Q, &C), &C);
        while (t.inf) {
            a0 = 1 + splitmix64(&rngw) % (C.r - 1);
            t = ec_add(ec_mul(a0, P, &C), ec_mul(b0, Q, &C), &C);
        }
        uint64_t cy = t.y > C.half_p ? C.p - t.y : t.y;
        if (t.y > C.half_p) { a0 = r_neg(a0, &C); b0 = r_neg(b0, &C); }
        memset(&W[w], 0, sizeof(State));
        W[w].x = t.x; W[w].y = cy; W[w].nprev = 0;
        wa[w] = a0; wb[w] = b0;
        tlen[w] = 0; walker_steps[w] = 0; trail_start_wsteps[w] = 0;
        trail_start_state[w] = W[w]; trail_start_a[w] = a0; trail_start_b[w] = b0;
    }
    dpmask = (1u << 20) - 1;
    dptab = (DPE *)calloc(dpmask + 1, sizeof(DPE));
    uint64_t cur_adds = 0, esc = 0, lag2 = 0, caps = 0, dp_total = 0, rk = 0;
    int solved = 0, ncap = 0;
    int jmask = J->jtab - 1, L = J->L;
    uint64_t dpm = 4095ULL, trail_cap = 40ULL << 12;
    uint64_t dx[WALKERS], prod[WALKERS], inva[WALKERS];
    uint64_t spx[WALKERS], spy[WALKERS], sa[WALKERS], sb[WALKERS];
    int slow[WALKERS];
    while (!solved && cur_adds < 100000000ULL) {
        for (int w = 0; w < WALKERS; w++) {
            uint64_t rx = W[w].x;
            int lim = W[w].nprev;
            int lag = 0;
            for (int l = 2; l <= lim; l++) if (W[w].prev[l-1] == rx) { lag = l; break; }
            int idx = (int)(hash_x(rx) & (uint64_t)jmask);
            if (lag) {
                esc++; if (lag == 2) lag2++;
                int h0 = idx; idx = (h0 + 1) & jmask;
                for (int k = 1; k < J->jtab; k++) {
                    int ci = (h0 + k) & jmask;
                    Pt res = ec_add((Pt){W[w].x, W[w].y, 0}, (Pt){RC->jx[ci], RC->jy[ci], 0}, &C);
                    if (res.inf) continue;
                    uint64_t cx = res.x;
                    int clash = 0; int clim = L < lim ? L : lim;
                    for (int l = 0; l <= clim; l++) {
                        uint64_t hx = (l == 0) ? rx : W[w].prev[l-1];
                        if (hx == cx) { clash = 1; break; }
                    }
                    if (!clash || k == J->jtab - 1) { idx = ci; break; }
                }
            }
            spx[w] = RC->jx[idx]; spy[w] = RC->jy[idx];
            sa[w] = RC->ja[idx]; sb[w] = RC->jb[idx];
            if (rx == spx[w]) { slow[w] = 1; dx[w] = 1; }
            else { slow[w] = 0; dx[w] = pm_sub(spx[w], rx, &C); }
        }
        prod[0] = dx[0];
        for (int w = 1; w < WALKERS; w++) prod[w] = pm_mul(prod[w-1], dx[w], &C);
        uint64_t inv = pm_inv(prod[WALKERS-1], &C);
        for (int w = WALKERS - 1; w >= 1; w--) {
            inva[w] = pm_mul(inv, prod[w-1], &C); inv = pm_mul(inv, dx[w], &C);
        }
        inva[0] = inv;
        for (int w = 0; w < WALKERS; w++) {
            State old = W[w];
            uint64_t nx, ny, na, nb;
            int restart = 0;
            if (!slow[w]) {
                uint64_t lm = pm_mul(pm_sub(spy[w], old.y, &C), inva[w], &C);
                nx = pm_sub(pm_sub(pm_mul(lm, lm, &C), old.x, &C), spx[w], &C);
                ny = pm_sub(pm_mul(lm, pm_sub(old.x, nx, &C), &C), old.y, &C);
                na = r_add(wa[w], sa[w], &C);
                nb = r_add(wb[w], sb[w], &C);
            } else {
                Pt res = ec_add((Pt){old.x, old.y, 0}, (Pt){spx[w], spy[w], 0}, &C);
                if (res.inf) { restart = 1; nx = ny = na = nb = 0; }
                else { nx = res.x; ny = res.y; na = r_add(wa[w], sa[w], &C); nb = r_add(wb[w], sb[w], &C); }
            }
            cur_adds++; walker_steps[w]++; tlen[w]++;
            if (!restart) {
                int neg = ny > C.half_p;
                if (neg) { ny = C.p - ny; na = r_neg(na, &C); nb = r_neg(nb, &C); }
                State T; memset(&T, 0, sizeof(T));
                T.x = nx; T.y = ny; push_prev(&T, old);
                W[w] = T; wa[w] = na; wb[w] = nb;
                if ((nx & dpm) == 0) {
                    uint64_t oa, ob;
                    if (dp_hit(nx, na, nb, &oa, &ob)) {
                        dp_total++;
                        if (ob != nb) {
                            uint64_t num = r_sub(oa, na, &C);
                            uint64_t den = r_sub(nb, ob, &C);
                            rk = r_mul(num, mod_pow(den, C.r - 2, C.r), &C);
                            solved = 1; break;
                        } else restart = 1;
                    } else {
                        tlen[w] = 0;
                        trail_start_state[w] = W[w];
                        trail_start_a[w] = wa[w]; trail_start_b[w] = wb[w];
                        trail_start_wsteps[w] = walker_steps[w];
                    }
                } else if (tlen[w] >= trail_cap) {
                    caps++;
                    if (ncap < 16) {
                        CapCert *ev = &certs[ncap];
                        memset(ev, 0, sizeof(*ev));
                        ev->job_id = job_id; ev->cap_index = ncap; ev->walker = w;
                        ev->cap_global_adds = cur_adds;
                        ev->trail_start_wsteps = trail_start_wsteps[w];
                        ev->trail_length = walker_steps[w] - trail_start_wsteps[w];
                        ev->trail_start = trail_start_state[w];
                        ev->trail_start_a = trail_start_a[w]; ev->trail_start_b = trail_start_b[w];
                        ev->cap_state = W[w]; ev->cap_a = wa[w]; ev->cap_b = wb[w];
                        cycle_certify(ev, RC, &C);
                        ncap++;
                    }
                    restart = 1;
                }
            }
            if (restart) {
                uint64_t a0 = 1 + splitmix64(&rngw) % (C.r - 1);
                uint64_t b0 = 1 + splitmix64(&rngw) % (C.r - 1);
                Pt t = ec_add(ec_mul(a0, P, &C), ec_mul(b0, Q, &C), &C);
                while (t.inf) {
                    a0 = 1 + splitmix64(&rngw) % (C.r - 1);
                    t = ec_add(ec_mul(a0, P, &C), ec_mul(b0, Q, &C), &C);
                }
                uint64_t cy = t.y > C.half_p ? C.p - t.y : t.y;
                if (t.y > C.half_p) { a0 = r_neg(a0, &C); b0 = r_neg(b0, &C); }
                memset(&W[w], 0, sizeof(State));
                W[w].x = t.x; W[w].y = cy; W[w].nprev = 0;
                wa[w] = a0; wb[w] = b0; tlen[w] = 0;
                trail_start_state[w] = W[w];
                trail_start_a[w] = a0; trail_start_b[w] = b0;
                trail_start_wsteps[w] = walker_steps[w];
            }
        }
    }
    JS->solved = solved; JS->adds = cur_adds; JS->rk = rk; JS->esc = esc;
    JS->lag2 = lag2; JS->caps = caps; JS->dp_hits = dp_total; JS->ncap = ncap;
    *ncap_out = ncap;
    free(dptab); dptab = NULL;
}

static void print_state_json(const State *S) {
    printf("{\"x\":%llu,\"y\":%llu,\"nprev\":%d,\"prev\":[",
           (unsigned long long)S->x, (unsigned long long)S->y, S->nprev);
    for (int i = 0; i < S->nprev; i++) printf("%llu%s", (unsigned long long)S->prev[i], i+1<S->nprev?",":"");
    printf("]}");
}

int main(void) {
    RunCtx RC[2]; JobSum JS[2]; CapCert certs[2][16]; int ncap[2];
    memset(JS, 0, sizeof(JS)); memset(certs, 0, sizeof(certs)); memset(ncap, 0, sizeof(ncap));
    for (int j = 0; j < 2; j++) run_job(j, &RC[j], &JS[j], certs[j], &ncap[j]);
    printf("{\n");
    printf("  \"jobs\": [\n");
    for (int j = 0; j < 2; j++) {
        const JobSpec *J = &JOBS[j]; RunCtx *r = &RC[j]; JobSum *s = &JS[j];
        printf("    {\"name\":\"%s\",\"jtab\":%d,\"L\":%d,\"p\":%llu,\"r\":%llu,\"a\":%llu,\"b\":%llu,\"px\":%llu,\"py\":%llu,\"qx\":%llu,\"qy\":%llu,\"sec\":%llu,\"sj\":%llu,\"sw\":%llu,",
               J->name, J->jtab, J->L,
               (unsigned long long)J->p, (unsigned long long)J->r,
               (unsigned long long)J->a, (unsigned long long)J->b,
               (unsigned long long)J->px, (unsigned long long)J->py,
               (unsigned long long)r->qx, (unsigned long long)r->qy,
               (unsigned long long)J->sec,
               (unsigned long long)J->sj, (unsigned long long)J->sw);
        printf("\"solved\":%llu,\"adds\":%llu,\"rk\":%llu,\"esc\":%llu,\"lag2\":%llu,\"caps\":%llu,\"dp_hits\":%llu,\"ncap\":%d,",
               (unsigned long long)s->solved, (unsigned long long)s->adds,
               (unsigned long long)s->rk, (unsigned long long)s->esc,
               (unsigned long long)s->lag2, (unsigned long long)s->caps,
               (unsigned long long)s->dp_hits, s->ncap);
        printf("\"jumps\":[");
        for (int i = 0; i < J->jtab; i++) {
            printf("{\"da\":%llu,\"db\":%llu,\"x\":%llu,\"y\":%llu}%s",
                   (unsigned long long)r->ja[i], (unsigned long long)r->jb[i],
                   (unsigned long long)r->jx[i], (unsigned long long)r->jy[i],
                   i+1<J->jtab?",":"");
        }
        printf("],\"cap_events\":[");
        for (int c = 0; c < ncap[j]; c++) {
            CapCert *e = &certs[j][c];
            printf("{\"job\":\"%s\",\"cap_index\":%d,\"walker\":%d,\"cap_global_adds\":%llu,\"trail_start_wsteps\":%llu,\"trail_length\":%llu,\"trail_start_a\":%llu,\"trail_start_b\":%llu,\"cap_a\":%llu,\"cap_b\":%llu,\"trail_start\":",
                   J->name, e->cap_index, e->walker,
                   (unsigned long long)e->cap_global_adds,
                   (unsigned long long)e->trail_start_wsteps,
                   (unsigned long long)e->trail_length,
                   (unsigned long long)e->trail_start_a,
                   (unsigned long long)e->trail_start_b,
                   (unsigned long long)e->cap_a,
                   (unsigned long long)e->cap_b);
            print_state_json(&e->trail_start);
            printf(",\"cap_state\":"); print_state_json(&e->cap_state);
            printf(",\"has_repeat\":%d,\"mu\":%llu,\"lambda\":%llu,\"first_repeat\":%llu,\"dp_hits_in_trail\":%llu,\"repeat_state\":",
                   e->has_repeat, (unsigned long long)e->mu, (unsigned long long)e->lambda,
                   (unsigned long long)e->first_repeat, (unsigned long long)e->dp_hits);
            State RS; memset(&RS, 0, sizeof(RS));
            RS.x = e->repeat_state_x; RS.y = e->repeat_state_y; RS.nprev = e->repeat_nprev;
            for (int i = 0; i < MAXPREV; i++) RS.prev[i] = e->repeat_state_prev[i];
            print_state_json(&RS);
            printf("}%s", c+1<ncap[j]?",":"");
        }
        printf("]}%s\n", j==0?",":"");
    }
    printf("  ]\n}\n");
    return 0;
}
