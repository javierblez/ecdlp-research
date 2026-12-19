/*
 * T-1942 fresh no-peer-code C11 pthreads multi-target negation-walk (A=2) engine.
 * Compact 8-byte packed VisitEnt (43-bit x | 6-bit node | 1-bit sign_e | 14-bit tid)
 * for exact, zero-saturation microscopic merge tracking up to m = 32.
 */
#include <inttypes.h>
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef uint64_t u64;
typedef unsigned __int128 u128;

#define MAXM 32
#define MAXW 64
#define NJ   256
#define HN   8

/* 8-byte packed VisitEnt layout:
 *  bits  0..42 (43 bits): x_std (p < 6*2^40 < 2^43)
 *  bits 43..48 ( 6 bits): node  (0..32)
 *  bit  49     ( 1 bit ): sign_bit (1 if sign_e > 0 else 0)
 *  bits 50..63 (14 bits): tid   (1..16383; 0 == empty slot)
 */
#define VE_X_MASK    ((UINT64_C(1) << 43) - 1)
#define VE_PACK(x, node, se, tid) \
    (((x) & VE_X_MASK) | (((u64)(node) & 63ULL) << 43) | (((se) > 0 ? 1ULL : 0ULL) << 49) | (((u64)(tid) & 16383ULL) << 50))
#define VE_X(v)      ((v) & VE_X_MASK)
#define VE_NODE(v)   ((int)(((v) >> 43) & 63ULL))
#define VE_SIGN(v)   ((((v) >> 49) & 1ULL) ? 1 : -1)
#define VE_TID(v)    ((uint32_t)(((v) >> 50) & 16383ULL))

typedef struct {
    int cidx;
    int bits;
    u64 p, r, px, py, b;
    u64 pinv, r1, r2;
} Curve;

typedef struct {
    u64 x, y;
    int inf;
} Pt;

static inline u64 m_redc(const Curve *cv, u128 T) {
    u64 m = (u64)T * cv->pinv;
    u128 t = (T + (u128)m * cv->p) >> 64;
    u64 res = (u64)t;
    return (res >= cv->p) ? (res - cv->p) : res;
}
static inline u64 m_mul(const Curve *cv, u64 a, u64 b) { return m_redc(cv, (u128)a * (u128)b); }
static inline u64 m_add(const Curve *cv, u64 a, u64 b) { u64 s = a + b; return (s >= cv->p) ? (s - cv->p) : s; }
static inline u64 m_sub(const Curve *cv, u64 a, u64 b) { return (a >= b) ? (a - b) : (a + cv->p - b); }
static inline u64 m_to(const Curve *cv, u64 a) { return m_mul(cv, a, cv->r2); }
static u64 m_pow(const Curve *cv, u64 a, u64 e) {
    u64 res = cv->r1;
    while (e) { if (e & 1) res = m_mul(cv, res, a); a = m_mul(cv, a, a); e >>= 1; }
    return res;
}
static inline u64 m_inv(const Curve *cv, u64 a) { return m_pow(cv, a, cv->p - 2); }

static inline u64 r_add(u64 a, u64 b, u64 r) { u64 s = a + b; return (s >= r) ? (s - r) : s; }
static inline u64 r_sub(u64 a, u64 b, u64 r) { return (a >= b) ? (a - b) : (a + r - b); }
static inline u64 r_neg(u64 a, u64 r) { return a ? (r - a) : 0; }
static inline u64 r_sgn(int s, u64 a, u64 r) { return (s > 0) ? a : r_neg(a, r); }

static Pt ec_add(const Curve *cv, Pt A, Pt B) {
    if (A.inf) return B;
    if (B.inf) return A;
    u64 lam;
    if (A.x == B.x) {
        if (m_add(cv, A.y, B.y) == 0) { Pt O = {0, 0, 1}; return O; }
        u64 x2 = m_mul(cv, A.x, A.x);
        u64 num = m_add(cv, m_add(cv, x2, x2), x2);
        lam = m_mul(cv, num, m_inv(cv, m_add(cv, A.y, A.y)));
    } else {
        lam = m_mul(cv, m_sub(cv, B.y, A.y), m_inv(cv, m_sub(cv, B.x, A.x)));
    }
    Pt C; C.inf = 0;
    C.x = m_sub(cv, m_sub(cv, m_mul(cv, lam, lam), A.x), B.x);
    C.y = m_sub(cv, m_mul(cv, lam, m_sub(cv, A.x, C.x)), A.y);
    return C;
}

static Pt ec_mul(const Curve *cv, u64 k, Pt P) {
    Pt R = {0, 0, 1};
    while (k) { if (k & 1) R = ec_add(cv, R, P); P = ec_add(cv, P, P); k >>= 1; }
    return R;
}

static inline u64 sm64(u64 *s) {
    u64 z = (*s += UINT64_C(0x9E3779B97F4A7C15));
    z = (z ^ (z >> 30)) * UINT64_C(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94D049BB133111EB);
    return z ^ (z >> 31);
}
static inline u64 mix64_val(u64 z) {
    z = (z ^ (z >> 30)) * UINT64_C(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94D049BB133111EB);
    return z ^ (z >> 31);
}

typedef struct { u64 s[4]; } Rng;
static inline u64 rotl64(u64 x, int k) { return (x << k) | (x >> (64 - k)); }
static void rng_seed(Rng *g, u64 seed) { for (int i = 0; i < 4; i++) g->s[i] = sm64(&seed); }
static inline u64 rng_next(Rng *g) {
    u64 r = rotl64(g->s[1] * 5, 7) * 9;
    u64 t = g->s[1] << 17;
    g->s[2] ^= g->s[0]; g->s[3] ^= g->s[1];
    g->s[1] ^= g->s[2]; g->s[0] ^= g->s[3];
    g->s[2] ^= t; g->s[3] = rotl64(g->s[3], 45);
    return r;
}

typedef struct {
    int par[MAXM + 1], sg[MAXM + 1], known[MAXM + 1];
    u64 pt[MAXM + 1], val[MAXM + 1], badrel, r;
} UF;

static void uf_init(UF *uf, int m, u64 r) {
    uf->r = r; uf->badrel = 0;
    for (int i = 0; i <= m; i++) {
        uf->par[i] = i; uf->sg[i] = 1; uf->pt[i] = 0; uf->known[i] = 0; uf->val[i] = 0;
    }
    uf->known[m] = 1; uf->val[m] = 0;
}

static int uf_find(UF *uf, int v, int *s_out, u64 *p_out) {
    int path[MAXM + 2], n = 0, u = v;
    while (uf->par[u] != u) { path[n++] = u; u = uf->par[u]; }
    int root = u, cs = 1; u64 cp = 0;
    for (int i = n - 1; i >= 0; i--) {
        int w = path[i], sw = uf->sg[w]; u64 pw = uf->pt[w];
        int ns = sw * cs; u64 np = r_add(r_sgn(sw, cp, uf->r), pw, uf->r);
        uf->sg[w] = ns; uf->pt[w] = np; uf->par[w] = root;
        cs = ns; cp = np;
    }
    if (n == 0) { *s_out = 1; *p_out = 0; } else { *s_out = cs; *p_out = cp; }
    return root;
}

static int uf_would_close(UF *uf, int u, int e1s, int v, int e2s) {
    int su, sv; u64 pu, pv;
    int ru = uf_find(uf, u, &su, &pu);
    int rv = uf_find(uf, v, &sv, &pv);
    if (ru != rv) return !(uf->known[ru] && uf->known[rv]);
    if (uf->known[ru]) return 0;
    return (su != e1s * e2s * sv);
}

static int uf_relate(UF *uf, int u, int v, int eps, u64 d) {
    int su, sv; u64 pu, pv;
    int ru = uf_find(uf, u, &su, &pu);
    int rv = uf_find(uf, v, &sv, &pv);
    u64 r = uf->r;
    if (ru != rv) {
        int both_known = (uf->known[ru] && uf->known[rv]);
        u64 t = r_sgn(su, r_sub(r_add(r_sgn(eps, pv, r), d, r), pu, r), r);
        int ns = su * eps * sv;
        uf->par[ru] = rv; uf->sg[ru] = ns; uf->pt[ru] = t;
        if (uf->known[ru]) {
            u64 x = r_sgn(ns, r_sub(uf->val[ru], t, r), r);
            if (uf->known[rv]) { if (uf->val[rv] != x) uf->badrel++; }
            else { uf->known[rv] = 1; uf->val[rv] = x; }
        }
        return both_known ? 0 : 1;
    } else {
        if (su == eps * sv) {
            u64 diff = r_sub(pu, r_add(r_sgn(eps, pv, r), d, r), r);
            if (diff != 0 && !uf->known[ru]) uf->badrel++;
            return 0;
        }
        u64 t = r_sub(r_add(r_sgn(eps, pv, r), d, r), pu, r);
        u64 inv2 = (r + 1) >> 1;
        t = r_sgn(su, (u64)(((u128)t * (u128)inv2) % (u128)r), r);
        if (uf->known[ru]) { if (uf->val[ru] != t) uf->badrel++; return 0; }
        else { uf->known[ru] = 1; uf->val[ru] = t; return 1; }
    }
}

typedef struct {
    u64 x, c;
    int id;
    int8_t e;
    uint8_t used;
    uint32_t tid;
} DPEnt;

typedef struct {
    Pt R;
    u64 x_std, c, steps, h[HN], m_start_adds;
    int8_t e;
    int id, hp, esc;
    uint32_t tid, m_tid, locked_tid;
    uint8_t m_useful;
} Walker;

static inline void canon_walker(const Curve *cv, Walker *w) {
    u64 y_std = m_redc(cv, (u128)w->R.y);
    u64 halfp = (cv->p - 1) >> 1;
    if (y_std > halfp) {
        w->R.y = cv->p - w->R.y;
        w->c = r_neg(w->c, cv->r);
        if (w->id >= 0) w->e = (int8_t)(-w->e);
    }
    w->x_std = m_redc(cv, (u128)w->R.x);
}

static void reseed_walker(const Curve *cv, Walker *w, const Pt *PP, const Pt *Q,
                          Rng *rng, int is_tame, int target_j, uint32_t *next_tid, int *tid_ovf) {
    for (;;) {
        u64 a = 1 + (rng_next(rng) % (cv->r - 1));
        Pt R = ec_mul(cv, a, *PP);
        if (!is_tame) R = ec_add(cv, R, Q[target_j]);
        if (R.inf) continue;
        w->R = R; w->c = a; w->e = 1; w->id = is_tame ? -1 : target_j;
        w->steps = 0; w->esc = 0; w->hp = 0;
        for (int i = 0; i < HN; i++) w->h[i] = UINT64_MAX;
        canon_walker(cv, w);
        w->h[0] = w->x_std;
        uint32_t nt = (*next_tid)++;
        if (nt >= 16383u) { *tid_ovf = 1; nt = 1u + (nt % 16382u); }
        w->tid = nt;
        w->m_tid = 0; w->locked_tid = 0; w->m_useful = 0; w->m_start_adds = 0;
        return;
    }
}

typedef struct {
    int cidx, sess, m, db, esc, mode, W, nt;
    u64 adds, dps, nesc, cap_restarts;
    int censored, ok_verify;
    u64 badrel;
    u64 dp_hits_all, dp_hits_inf, dp_hits_closed, repeat_dp_locked;
    u64 m_found, m_useful_found;
    u64 m_dest_esc, m_u_dest_esc;
    u64 m_div_hist, m_u_div_hist;
    u64 m_dp_surv, m_u_dp_surv;
    u64 m_cap_lost, m_u_cap_lost;
    u64 m_closed;
    u64 eg_win_sum, eg_last_win, t_unf_solve;
    int v_full, dp_full, tid_ovf;
    u64 n_diff_nonzero;
} SessOut;

typedef struct {
    int cidx, sess, m, db, mode, W, nt_override, track_micro;
} PairJob;

static Curve g_curves[64];
static int g_ncurves = 0;
static PairJob *g_jobs = NULL;
static SessOut *g_outs = NULL;
static int g_njobs = 0;
static int g_next_job = 0;
static pthread_mutex_t g_lock = PTHREAD_MUTEX_INITIALIZER;
static u64 g_seedbase = 19422026ULL;

static inline u64 v_lookup(const u64 *vt, size_t vmask, u64 x) {
    size_t idx = (size_t)(mix64_val(x) & vmask);
    for (;;) {
        u64 val = vt[idx];
        if (val == 0) return 0;
        if (VE_X(val) == x) return val;
        idx = (idx + 1) & vmask;
    }
}

static inline void v_insert(u64 *vt, size_t vmask, size_t *v_used, size_t v_lim, int *v_full,
                            u64 x, uint32_t tid, int node, int sign_e) {
    if (*v_used >= v_lim) { *v_full = 1; return; }
    size_t idx = (size_t)(mix64_val(x) & vmask);
    for (;;) {
        u64 val = vt[idx];
        if (val == 0) {
            vt[idx] = VE_PACK(x, node, sign_e, tid);
            (*v_used)++;
            return;
        }
        if (VE_X(val) == x) return;
        idx = (idx + 1) & vmask;
    }
}

static SessOut run_single_arm(const Curve *cv, const Pt *PP, const Pt *Q, const u64 *npl,
                              const Pt *S, const u64 *SA, const Rng *sess_rng_state,
                              const PairJob *jb, int esc,
                              DPEnt *dp_tab, size_t dp_sz, u64 *v_tab, size_t v_sz) {
    SessOut out;
    memset(&out, 0, sizeof(out));
    int m = jb->m, db = jb->db, W = jb->W, mode = jb->mode;
    int nt = jb->nt_override;
    if (nt < 0) {
        nt = (int)floor((double)W / (1.0 + sqrt((double)m)) + 0.5);
        if (nt < 1) nt = 1;
        if (nt > W - 1) nt = W - 1;
    }
    out.cidx = cv->cidx; out.sess = jb->sess; out.m = m; out.db = db;
    out.esc = esc; out.mode = mode; out.W = W; out.nt = nt;

    Rng rng = *sess_rng_state;
    for (int i = 0; i < (m * 13 + db * 7 + mode * 5 + 11); i++) rng_next(&rng);

    Rng erng;
    rng_seed(&erng, sess_rng_state->s[0] ^ ((u64)m << 32) ^ ((u64)db << 16) ^ UINT64_C(0xE5CA9E1942));

    memset(dp_tab, 0, dp_sz * sizeof(DPEnt));
    size_t dp_mask = dp_sz - 1, dp_used = 0, dp_lim = (dp_sz * 3) / 4;

    size_t v_mask = (v_sz > 0) ? (v_sz - 1) : 0;
    size_t v_used = 0, v_lim = (v_sz * 3) / 4;
    if (jb->track_micro && v_tab) memset(v_tab, 0, v_sz * sizeof(u64));

    UF uf;
    uf_init(&uf, m, cv->r);

    Walker ws[MAXW];
    u64 den[MAXW], pre[MAXW], iv[MAXW];
    int jj[MAXW], spec[MAXW], did_esc[MAXW];
    uint32_t next_tid = 1;

    for (int i = 0; i < W; i++) {
        int is_tame = (i < nt);
        int tj = is_tame ? 0 : ((i - nt) % m);
        reseed_walker(cv, &ws[i], PP, Q, &rng, is_tame, tj, &next_tid, &out.tid_ovf);
        if (jb->track_micro && v_tab) {
            int nd = is_tame ? m : tj;
            int se = is_tame ? 1 : (int)ws[i].e;
            v_insert(v_tab, v_mask, &v_used, v_lim, &out.v_full, ws[i].x_std, ws[i].tid, nd, se);
        }
    }

    u64 adds = 0, dps = 0, nesc = 0, cap_restarts = 0;
    u64 cap = UINT64_C(20) << db;
    u64 dpmask = (UINT64_C(1) << db) - 1;
    u64 capadds = (u64)(80.0 * sqrt((double)cv->r) * sqrt((double)m) + 1000.0);
    int done = 0, censored = 0;

    while (!done) {
        for (int i = 0; i < W; i++) {
            Walker *w = &ws[i];
            int j = (int)(mix64_val(w->x_std) & (NJ - 1));
            did_esc[i] = w->esc;
            if (w->esc) {
                if (esc == 1) j = (j + 1) & (NJ - 1);
                else j = (j + 1 + (int)(rng_next(&erng) % (NJ - 1))) & (NJ - 1);
                w->esc = 0;
            }
            jj[i] = j;
            u64 d = m_sub(cv, w->R.x, S[j].x);
            spec[i] = (d == 0);
            den[i] = (d == 0) ? cv->r1 : d;
        }
        u64 acc = cv->r1;
        for (int i = 0; i < W; i++) { pre[i] = acc; acc = m_mul(cv, acc, den[i]); }
        u64 ia = m_inv(cv, acc);
        for (int i = W - 1; i >= 0; i--) { iv[i] = m_mul(cv, ia, pre[i]); ia = m_mul(cv, ia, den[i]); }

        for (int i = 0; i < W && !done; i++) {
            Walker *w = &ws[i];
            int j = jj[i];
            adds++;
            if (adds > capadds) { censored = 1; done = 1; break; }

            if (spec[i]) {
                Pt X = ec_add(cv, w->R, S[j]);
                if (X.inf) {
                    if (w->m_tid) { out.m_cap_lost++; if (w->m_useful) out.m_u_cap_lost++; }
                    reseed_walker(cv, w, PP, Q, &rng, w->id < 0, w->id < 0 ? 0 : w->id, &next_tid, &out.tid_ovf);
                    continue;
                }
                w->R = X;
            } else {
                u64 lam = m_mul(cv, m_sub(cv, w->R.y, S[j].y), iv[i]);
                u64 x3 = m_sub(cv, m_sub(cv, m_mul(cv, lam, lam), w->R.x), S[j].x);
                u64 y3 = m_sub(cv, m_mul(cv, lam, m_sub(cv, w->R.x, x3)), w->R.y);
                w->R.x = x3; w->R.y = y3;
            }
            w->c = r_add(w->c, SA[j], cv->r);
            w->steps++;
            canon_walker(cv, w);

            u64 xn = w->x_std;
            int hit_lag = 0;
            for (int g = 2; g <= 4; g++) {
                if (w->h[(w->hp - (g - 1)) & (HN - 1)] == xn) { hit_lag = g; break; }
            }
            if (hit_lag) { nesc++; w->esc = 1; }
            w->hp = (w->hp + 1) & (HN - 1);
            w->h[w->hp] = xn;

            int cur_node = (w->id < 0) ? m : w->id;
            int cur_e = (w->id < 0) ? 1 : (int)w->e;

            if (jb->track_micro && v_tab) {
                u64 ve = v_lookup(v_tab, v_mask, xn);
                if (w->m_tid != 0) {
                    if (ve == 0 || VE_TID(ve) != w->m_tid) {
                        if (did_esc[i]) {
                            out.m_dest_esc++;
                            if (w->m_useful) out.m_u_dest_esc++;
                        } else {
                            out.m_div_hist++;
                            if (w->m_useful) out.m_u_div_hist++;
                        }
                        w->m_tid = 0; w->m_useful = 0;
                        if (ve == 0) {
                            v_insert(v_tab, v_mask, &v_used, v_lim, &out.v_full, xn, w->tid, cur_node, cur_e);
                            w->locked_tid = 0;
                        }
                    }
                } else {
                    if (ve == 0) {
                        v_insert(v_tab, v_mask, &v_used, v_lim, &out.v_full, xn, w->tid, cur_node, cur_e);
                        w->locked_tid = 0;
                    } else {
                        uint32_t ptid = VE_TID(ve);
                        int pnode = VE_NODE(ve), pe = VE_SIGN(ve);
                        if (ptid != w->tid && ptid != w->locked_tid) {
                            int useful = uf_would_close(&uf, pnode, pe, cur_node, cur_e);
                            out.m_found++;
                            if (useful) out.m_useful_found++;
                            w->m_tid = ptid;
                            w->m_useful = (uint8_t)useful;
                            w->m_start_adds = adds;
                        } else if (ptid == w->tid && w->id >= 0 && pe != cur_e && w->locked_tid != w->tid) {
                            int useful = uf_would_close(&uf, cur_node, pe, cur_node, cur_e);
                            if (useful) {
                                out.m_found++;
                                out.m_useful_found++;
                                w->m_tid = ptid;
                                w->m_useful = 1;
                                w->m_start_adds = adds;
                            }
                        }
                    }
                }
            }

            if ((xn & dpmask) == 0) {
                dps++;
                w->steps = 0;
                size_t t = (size_t)(mix64_val(xn) & dp_mask);
                while (dp_tab[t].used && dp_tab[t].x != xn) t = (t + 1) & dp_mask;
                if (dp_tab[t].used) {
                    out.dp_hits_all++;
                    DPEnt *e1 = &dp_tab[t];
                    int u = (e1->id < 0) ? m : e1->id;
                    int v = (w->id < 0) ? m : w->id;
                    int closed = 0;
                    if (!(u == m && v == m)) {
                        int e1s = (u == m) ? 1 : (int)e1->e;
                        int e2s = (v == m) ? 1 : (int)w->e;
                        u64 dd = r_sgn(e1s, r_sub(w->c, e1->c, cv->r), cv->r);
                        if (!(u == v && e1s == e2s)) {
                            out.dp_hits_inf++;
                            closed = uf_relate(&uf, u, v, e1s * e2s, dd);
                            out.dp_hits_closed += (u64)closed;
                        }
                    }
                    if (jb->track_micro) {
                        if (w->m_tid != 0) {
                            out.m_dp_surv++;
                            if (w->m_useful) out.m_u_dp_surv++;
                            if (closed) {
                                out.m_closed++;
                                u64 lag = adds - w->m_start_adds;
                                out.eg_win_sum += lag;
                                out.eg_last_win = lag;
                            }
                            w->locked_tid = w->m_tid;
                            w->m_tid = 0; w->m_useful = 0;
                        } else if (w->locked_tid != 0) {
                            out.repeat_dp_locked++;
                            if (closed) out.m_closed++;
                        } else if (closed) {
                            out.m_closed++;
                        }
                    } else if (closed) {
                        out.m_closed++;
                    }
                    if (closed) {
                        int all = 1;
                        for (int q = 0; q < m; q++) {
                            int s_; u64 p_;
                            int rt = uf_find(&uf, q, &s_, &p_);
                            if (!uf.known[rt]) { all = 0; break; }
                        }
                        if (all) done = 1;
                    }
                    if (!done && (mode == 1 || mode == 2)) {
                        reseed_walker(cv, w, PP, Q, &rng, w->id < 0, w->id < 0 ? 0 : w->id, &next_tid, &out.tid_ovf);
                        if (jb->track_micro && v_tab) {
                            int nd = (w->id < 0) ? m : w->id;
                            int se = (w->id < 0) ? 1 : (int)w->e;
                            v_insert(v_tab, v_mask, &v_used, v_lim, &out.v_full, w->x_std, w->tid, nd, se);
                        }
                    }
                } else {
                    if (dp_used < dp_lim) {
                        dp_tab[t].x = xn; dp_tab[t].c = w->c; dp_tab[t].id = w->id;
                        dp_tab[t].e = w->e; dp_tab[t].used = 1; dp_tab[t].tid = w->tid;
                        dp_used++;
                    } else {
                        out.dp_full = 1;
                    }
                    if (mode == 2) {
                        if (w->m_tid) { out.m_cap_lost++; if (w->m_useful) out.m_u_cap_lost++; }
                        reseed_walker(cv, w, PP, Q, &rng, w->id < 0, w->id < 0 ? 0 : w->id, &next_tid, &out.tid_ovf);
                        if (jb->track_micro && v_tab) {
                            int nd = (w->id < 0) ? m : w->id;
                            int se = (w->id < 0) ? 1 : (int)w->e;
                            v_insert(v_tab, v_mask, &v_used, v_lim, &out.v_full, w->x_std, w->tid, nd, se);
                        }
                    }
                }
            } else if (w->steps > cap) {
                cap_restarts++;
                if (w->m_tid) {
                    out.m_cap_lost++;
                    if (w->m_useful) out.m_u_cap_lost++;
                }
                reseed_walker(cv, w, PP, Q, &rng, w->id < 0, w->id < 0 ? 0 : w->id, &next_tid, &out.tid_ovf);
                if (jb->track_micro && v_tab) {
                    int nd = (w->id < 0) ? m : w->id;
                    int se = (w->id < 0) ? 1 : (int)w->e;
                    v_insert(v_tab, v_mask, &v_used, v_lim, &out.v_full, w->x_std, w->tid, nd, se);
                }
            }
        }
    }

    u64 t_unf = 0;
    for (int i = 0; i < W; i++) t_unf += ws[i].steps;

    out.adds = adds; out.dps = dps; out.nesc = nesc; out.cap_restarts = cap_restarts;
    out.censored = censored; out.badrel = uf.badrel; out.t_unf_solve = t_unf;

    if (!censored) {
        int ok = 1;
        for (int q = 0; q < m; q++) {
            int s_; u64 p_;
            int rt = uf_find(&uf, q, &s_, &p_);
            u64 rec = r_add(r_sgn(s_, uf.val[rt], cv->r), p_, cv->r);
            Pt V = ec_mul(cv, rec, *PP);
            if (rec != npl[q] || V.inf || V.x != Q[q].x || V.y != Q[q].y) {
                ok = 0;
                out.n_diff_nonzero++;
            }
        }
        out.ok_verify = ok;
    }
    return out;
}

typedef struct { size_t dp_sz, v_sz; } WorkerCfg;

static void *worker_fn(void *arg) {
    WorkerCfg *cfg = (WorkerCfg *)arg;
    DPEnt *dp_tab = (DPEnt *)malloc(cfg->dp_sz * sizeof(DPEnt));
    u64 *v_tab = cfg->v_sz ? (u64 *)malloc(cfg->v_sz * sizeof(u64)) : NULL;
    if (!dp_tab || (cfg->v_sz && !v_tab)) { fprintf(stderr, "OOM\n"); exit(3); }

    for (;;) {
        pthread_mutex_lock(&g_lock);
        int k = g_next_job++;
        pthread_mutex_unlock(&g_lock);
        if (k >= g_njobs) break;

        const PairJob *jb = &g_jobs[k];
        const Curve *cv = &g_curves[jb->cidx];
        Pt PP = { m_to(cv, cv->px), m_to(cv, cv->py), 0 };

        Rng rng;
        rng_seed(&rng, g_seedbase * UINT64_C(1000003) + (u64)cv->cidx * UINT64_C(7919)
                      + (u64)jb->sess * UINT64_C(104729) + 1);
        u64 npl[MAXM];
        Pt Q[MAXM];
        for (int j = 0; j < MAXM; j++) {
            npl[j] = 1 + (rng_next(&rng) % (cv->r - 1));
            Q[j] = ec_mul(cv, npl[j], PP);
        }
        u64 SA[NJ];
        Pt S[NJ];
        for (int j = 0; j < NJ; j++) {
            SA[j] = 1 + (rng_next(&rng) % (cv->r - 1));
            S[j] = ec_mul(cv, SA[j], PP);
        }
        Rng sess_state = rng;

        g_outs[2 * k]     = run_single_arm(cv, &PP, Q, npl, S, SA, &sess_state, jb, 0, dp_tab, cfg->dp_sz, v_tab, cfg->v_sz);
        g_outs[2 * k + 1] = run_single_arm(cv, &PP, Q, npl, S, SA, &sess_state, jb, 1, dp_tab, cfg->dp_sz, v_tab, cfg->v_sz);
    }
    free(dp_tab); free(v_tab);
    return NULL;
}

static int load_curves(const char *path) {
    FILE *f = fopen(path, "r");
    if (!f) { perror("fopen curves"); return -1; }
    char line[512];
    while (fgets(line, sizeof(line), f)) {
        Curve c; memset(&c, 0, sizeof(c));
        if (sscanf(line, "%d %d %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64,
                   &c.cidx, &c.bits, &c.p, &c.r, &c.px, &c.py, &c.b) == 7) {
            if (c.p >= (UINT64_C(1) << 43)) { fprintf(stderr, "FATAL: p >= 2^43\n"); exit(2); }
            u64 inv = 1;
            for (int i = 0; i < 7; i++) inv *= (2 - c.p * inv);
            c.pinv = (u64)(-(int64_t)inv);
            c.r1 = (u64)(((u128)1 << 64) % (u128)c.p);
            c.r2 = (u64)(((u128)c.r1 * (u128)c.r1) % (u128)c.p);
            g_curves[g_ncurves++] = c;
        }
    }
    fclose(f);
    return g_ncurves;
}

static int parse_csv_ints(const char *s, int *arr, int maxn) {
    int n = 0; char buf[256];
    strncpy(buf, s, sizeof(buf) - 1); buf[sizeof(buf) - 1] = 0;
    char *tok = strtok(buf, ",");
    while (tok && n < maxn) { arr[n++] = atoi(tok); tok = strtok(NULL, ","); }
    return n;
}

int main(int argc, char **argv) {
    if (argc < 12) {
        fprintf(stderr, "Usage: %s curves.txt out.csv threads mode n_sess db_list m_list W nt_override track_micro v_pow2\n", argv[0]);
        return 1;
    }
    const char *cpath = argv[1], *opath = argv[2];
    int nthreads = atoi(argv[3]), mode = atoi(argv[4]), nsess = atoi(argv[5]);
    int dbs[8], ndbs = parse_csv_ints(argv[6], dbs, 8);
    int ms[16], nms = parse_csv_ints(argv[7], ms, 16);
    int W = atoi(argv[8]), nt_ov = atoi(argv[9]), track_micro = atoi(argv[10]), v_pow2 = atoi(argv[11]);

    if (load_curves(cpath) <= 0) return 1;
    int max_jobs = g_ncurves * nsess * ndbs * nms;
    g_jobs = (PairJob *)malloc((size_t)max_jobs * sizeof(PairJob));
    g_outs = (SessOut *)malloc((size_t)(2 * max_jobs) * sizeof(SessOut));
    g_njobs = 0;
    for (int di = 0; di < ndbs; di++)
        for (int mi = 0; mi < nms; mi++)
            for (int c = 0; c < g_ncurves; c++)
                for (int s = 0; s < nsess; s++)
                    g_jobs[g_njobs++] = (PairJob){ c, s, ms[mi], dbs[di], mode, W, nt_ov, track_micro };

    WorkerCfg cfg = { (size_t)1 << 20, track_micro ? ((size_t)1 << v_pow2) : 0 };
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    pthread_t th[64];
    if (nthreads > 64) nthreads = 64;
    for (int t = 0; t < nthreads; t++) pthread_create(&th[t], NULL, worker_fn, &cfg);
    for (int t = 0; t < nthreads; t++) pthread_join(th[t], NULL);

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dt = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);

    FILE *out = fopen(opath, "w");
    if (!out) { perror("fopen out"); return 1; }
    fprintf(out,
        "cidx,sess,m,db,esc,mode,W,nt,adds,dps,nesc,cap_restarts,censored,ok_verify,badrel,"
        "dp_hits_all,dp_hits_inf,dp_hits_closed,repeat_dp_locked,"
        "m_found,m_useful_found,m_dest_esc,m_u_dest_esc,m_div_hist,m_u_div_hist,"
        "m_dp_surv,m_u_dp_surv,m_cap_lost,m_u_cap_lost,m_closed,"
        "eg_win_sum,eg_last_win,t_unf_solve,v_full,dp_full,tid_ovf,n_diff_nonzero\n");

    for (int k = 0; k < 2 * g_njobs; k++) {
        const SessOut *o = &g_outs[k];
        fprintf(out,
            "%d,%d,%d,%d,%d,%d,%d,%d,%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%d,%d,%" PRIu64 ","
            "%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 ","
            "%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 ","
            "%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 ","
            "%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%d,%d,%d,%" PRIu64 "\n",
            o->cidx, o->sess, o->m, o->db, o->esc, o->mode, o->W, o->nt,
            o->adds, o->dps, o->nesc, o->cap_restarts, o->censored, o->ok_verify, o->badrel,
            o->dp_hits_all, o->dp_hits_inf, o->dp_hits_closed, o->repeat_dp_locked,
            o->m_found, o->m_useful_found, o->m_dest_esc, o->m_u_dest_esc, o->m_div_hist, o->m_u_div_hist,
            o->m_dp_surv, o->m_u_dp_surv, o->m_cap_lost, o->m_u_cap_lost, o->m_closed,
            o->eg_win_sum, o->eg_last_win, o->t_unf_solve, o->v_full, o->dp_full, o->tid_ovf, o->n_diff_nonzero);
    }
    fclose(out);
    fprintf(stderr, "sim1942 done: pair_jobs=%d (%d sessions) mode=%d threads=%d elapsed_s=%.2f\n",
            g_njobs, 2 * g_njobs, mode, nthreads, dt);
    free(g_jobs); free(g_outs);
    return 0;
}
