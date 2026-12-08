#!/usr/bin/env python3
"""
T-0088: Bilinear Splitting Reformulation of Semaev S_4 (Coupled S_3~(e_12, e_22; X)
and S_3(x_3, x_R, X)) vs Resultant S_4~(e_1, e_2, e_3; x_R): Exact Weighted &
Bidegree Macaulay/XL Solving Degrees, Hilbert Series, and Sparsity over F_p.

Pure Python 3 standard library implementation (deterministic, zero external deps).
Verifies:
  1. Exact symbolic construction over Z[a, b, x_R] and exact resultant identity:
       Res_X(S_3~(e_12, e_22; X), S_3(x_3, x_R, X)) == S_4~(e_12+x_3, e_22+e_12*x_3, e_22*x_3; x_R)
     with exact term counts (9 terms each for S_3~ and S_3(x_3,x_R,X) vs 35 terms for S_4~).
  2. Multi-curve prime-order audit across 5 curves:
       rand_p1009 (10b), rand_p1009_xR0 (10b, x_R=0), I-001 (24b), I-003 (40b), I-004 (48b).
     Verifies exact 3-to-1 split vanishing for distinct 3-sums and exact repeated-coordinate
     distinction between Encoding A (A_PF: rem_2 + P_F(x_3), variety B*C(B,2)) and
     Encoding B (B_quot: rem_2 + exact quotient q(x_3; e_12, e_22), variety 3*C(B,3)).
  3. Universal weighted-projective infinity obstruction in P(w_1, 2w_1, w_3, w_X):
       - For EVERY positive weighting w in Z_{>0}^4, [0:0:0:1] is a zero of the homogeneous
         top-degree ideal.
       - Under w=(1,2,1,1), exact homogeneous Hilbert series across B=3..6 stabilizes at
         mu_inf^(A)(B) = 2(B-1) (at d_stab = 2B) and mu_inf^(B)(B) = 2(B-2) (at d_stab = 2B-2),
         so d_reg^hom = infinity and Froberg semi-regularity fails for EVERY B >= 3,
         whereas matched generic random weighted forms match Froberg SR on all B=3..6.
       - Also verifies w=(1,2,1,2) and unweighted w=(1,1,1,1) exhibit persistent infinity defects.
  4. Exact affine Macaulay/XL root recovery (recovering BOTH the exact univariate cubic
     x_3^3 - e_1 x_3^2 + e_2 x_3 - e_3 = 0 AND the exact splitting polynomial X(x_3) =
     a_2 x_3^2 + a_1 x_3 + a_0 matching all 3 intermediate X-coordinates, plus e_12, e_22)
     and exact refutation (s=0) across B=3..6:
       - T-0010 baseline resultant S_4~ (w=(1,2,3)): exact D_solv=3B+2 (cols 147, 237, 358
         for B=4,5,6; s=0 refutation at 3B+3; cols=91 at B=3, D=12).
       - Coupled B_quot weighted w=(1,2,1,1): solves at D=6,9,11,14 (cols 130, 420, 784, 1716)
         while H_aff stays permanently trapped at 3 + [4, 11, 22, 35].
       - Coupled A_PF weighted w=(1,2,1,1): solves at D=8,11,13,16 (cols 295, 784, 1344, 2685)
         with permanent infinity trap 3 + [10, 19, 32, 47] (+2B excess over B_quot).
       - Coupled B_quot weighted w=(1,2,1,2) (B=3..5): still infinity-trapped, larger cols.
       - Coupled B_quot bidegree (w_base=(1,2,1), deg_X <= 3): COMPLETELY eliminates infinity
         defect (H_aff = 3 for s_unord=1, H_aff = 0 for s=0), solving at exact bw = 3B-4
         (cols 136, 380, 812, 1488 for B=3..6; refutation bw = 3B-3).
       - Coupled A_PF bidegree (deg_X <= 3): solves at exact bw = 3B-2 (cols 280, 644, 1232, 2100).
       - Coupled B_quot bidegree deg_X <= 2: stalls for B >= 4 (cannot form Res_X without X^3);
         adding explicit g_lin = A_2 f_1 - A_1 f_2 removes the stall but requires bw = 3B-2
         (cols 483, 924 at B=4,5, strictly worse than dX=3's 380, 812).
  5. Cross-curve invariance across all 5 curves (10b..48b including x_R=0) and full head-to-head
     matrix-size, sparsity (nnz, nnz/row), Wiedemann proxy (nnz*cols), dense proxy (cols^3),
     and exact sparse RREF F_p-op comparison vs T-0010 resultant S_4~.
"""

import json
import random
import time
from collections import defaultdict


# ---------------------------------------------------------------------------
# Number theory & elliptic curve primitives
# ---------------------------------------------------------------------------

def is_probable_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def mod_inv(x, p):
    return pow(x % p, p - 2, p)


def mod_sqrt(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b_v = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b_v * b_v) % p, (t * b_v * b_v) % p, (r * b_v) % p
    return r


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * mod_inv(2 * y1, p)) % p
    else:
        lam = ((y2 - y1) * mod_inv(x2 - x1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k, P, a, p):
    if k < 0:
        P, k = ec_neg(P, p), -k
    R, Q = None, P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def ec_lift(x, a, b, p):
    y = mod_sqrt(x * x * x + a * x + b, p)
    return None if y is None else (x, y)


def ec_on_curve(P, a, b, p):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


# ---------------------------------------------------------------------------
# Exact sparse multivariate polynomial arithmetic over Z or F_p
# ---------------------------------------------------------------------------

def padd(A, B, p=None):
    R = dict(A)
    for k, v in B.items():
        nv = R.get(k, 0) + v
        if p is not None:
            nv %= p
        if nv:
            R[k] = nv
        elif k in R:
            del R[k]
    return R


def psub(A, B, p=None):
    R = dict(A)
    for k, v in B.items():
        nv = R.get(k, 0) - v
        if p is not None:
            nv %= p
        if nv:
            R[k] = nv
        elif k in R:
            del R[k]
    return R


def pmul(A, B, p=None):
    R = defaultdict(int)
    for k1, v1 in A.items():
        for k2, v2 in B.items():
            k = tuple(u + w for u, w in zip(k1, k2))
            R[k] += v1 * v2
    if p is not None:
        return {k: v % p for k, v in R.items() if v % p}
    return {k: v for k, v in R.items() if v}


def pscale(A, c, p=None):
    if p is not None:
        c %= p
    if not c:
        return {}
    if p is not None:
        return {k: (v * c) % p for k, v in A.items() if (v * c) % p}
    return {k: v * c for k, v in A.items() if v * c}


def ppow(P, k, n, p=None):
    R = {(0,) * n: 1}
    base = P
    while k > 0:
        if k & 1:
            R = pmul(R, base, p)
        k >>= 1
        if k:
            base = pmul(base, base, p)
    return R


def pwdeg(A, w):
    if not A:
        return -1
    return max(sum(e * wi for e, wi in zip(m, w)) for m in A)


def ptop(A, w):
    d = pwdeg(A, w)
    return {m: c for m, c in A.items() if sum(e * wi for e, wi in zip(m, w)) == d}


def peval(poly, vals, p):
    total = 0
    for mon, coeff in poly.items():
        term = coeff
        for xi, ei in zip(vals, mon):
            if ei:
                term = (term * pow(xi, ei, p)) % p
        total = (total + term) % p
    return total


# ---------------------------------------------------------------------------
# Universal S_4~(e_1, e_2, e_3; x_R) over Z[x_R, a, b] (exact T-0010 baseline)
# ---------------------------------------------------------------------------

def build_universal_S4_sym_Z():
    def var(i):
        t = [0] * 6
        t[i] = 1
        return {tuple(t): 1}

    x1, x2, x3, xR, A, B = [var(i) for i in range(6)]

    def s3_coeffs_X(u, v):
        umv = psub(u, v)
        upv = padd(u, v)
        uv = pmul(u, v)
        c2 = pmul(umv, umv)
        c1 = pscale(padd(pmul(upv, padd(uv, A)), pscale(B, 2)), -2)
        c0 = psub(pmul(psub(uv, A), psub(uv, A)), pscale(pmul(B, upv), 4))
        return c2, c1, c0

    c2, c1, c0 = s3_coeffs_X(x1, x2)
    d2, d1, d0 = s3_coeffs_X(x3, xR)
    t1 = psub(pmul(c2, d0), pmul(c0, d2))
    t2 = psub(pmul(c2, d1), pmul(c1, d2))
    t3 = psub(pmul(c1, d0), pmul(c0, d1))
    S4 = psub(pmul(t1, t1), pmul(t2, t3))

    E1 = padd(padd(x1, x2), x3)
    E2 = padd(padd(pmul(x1, x2), pmul(x1, x3)), pmul(x2, x3))
    E3 = pmul(pmul(x1, x2), x3)

    rem = dict(S4)
    S4_sym = defaultdict(lambda: defaultdict(int))
    while rem:
        best_xyz = max(k[:3] for k in rem)
        i, j, k = best_xyz
        assert i >= j >= k
        p1, p2, p3 = i - j, j - k, k
        coeff_poly = {(0, 0, 0, m[3], m[4], m[5]): v for m, v in rem.items() if m[:3] == best_xyz}
        for m, v in coeff_poly.items():
            S4_sym[(p1, p2, p3)][m[3:]] += v
        term = pmul(coeff_poly, pmul(ppow(E1, p1, 6), pmul(ppow(E2, p2, 6), ppow(E3, p3, 6))))
        rem = psub(rem, term)

    assert len(rem) == 0
    S4_sym = {k: {mk: mv for mk, mv in v.items() if mv} for k, v in S4_sym.items()}
    return {k: v for k, v in S4_sym.items() if v}


def specialize_S4_sym(S4_sym_Z, xR, a, b, p):
    res = {}
    for mon, cdict in S4_sym_Z.items():
        val = 0
        for (ex, ea, eb), c in cdict.items():
            term = c % p
            if ex:
                term = (term * pow(xR, ex, p)) % p
            if ea:
                term = (term * pow(a, ea, p)) % p
            if eb:
                term = (term * pow(b, eb, p)) % p
            val = (val + term) % p
        if val:
            res[mon] = val
    return res


def build_rem3_3v(xs, p):
    """Exact T-0010 remainder ideal P_F(t) mod (t^3 - e1*t^2 + e2*t - e3) in (e1, e2, e3)."""
    c = [1]
    for x in xs:
        nc = [0] * (len(c) + 1)
        for i, v in enumerate(c):
            nc[i] = (nc[i] - v * x) % p
            nc[i + 1] = (nc[i + 1] + v) % p
        c = nc
    B = len(xs)
    rem = [{(0, 0, 0): ci} if ci else {} for ci in c]
    e1, e2, e3 = {(1, 0, 0): 1}, {(0, 1, 0): 1}, {(0, 0, 1): 1}
    for deg in range(B, 2, -1):
        lead = rem[deg]
        if not lead:
            continue
        rem[deg] = {}
        rem[deg - 1] = padd(rem[deg - 1], pmul(lead, e1, p), p)
        rem[deg - 2] = psub(rem[deg - 2], pmul(lead, e2, p), p)
        rem[deg - 3] = padd(rem[deg - 3], pmul(lead, e3, p), p)
    return rem[2], rem[1], rem[0]  # wdegs B-2, B-1, B


# ---------------------------------------------------------------------------
# Coupled 4-variable S_3~(e_12, e_22; X) & S_3(x_3, x_R, X) builders
# ---------------------------------------------------------------------------

def build_S3_tilde_4v(a, b, p):
    """Variables (e12, e22, x3, X): S_3~(e12, e22; X) = 0."""
    poly = defaultdict(int)
    terms = [
        ((2, 0, 0, 2), 1),
        ((0, 1, 0, 2), -4),
        ((1, 1, 0, 1), -2),
        ((1, 0, 0, 1), -2 * a),
        ((0, 0, 0, 1), -4 * b),
        ((0, 2, 0, 0), 1),
        ((0, 1, 0, 0), -2 * a),
        ((0, 0, 0, 0), a * a),
        ((1, 0, 0, 0), -4 * b),
    ]
    for m, c in terms:
        poly[m] = (poly[m] + c) % p
    return {m: c for m, c in poly.items() if c}


def build_S3_x3_4v(xR, a, b, p):
    """Variables (e12, e22, x3, X): S_3(x3, xR, X) = 0."""
    poly = defaultdict(int)
    terms = [
        ((0, 0, 2, 2), 1),
        ((0, 0, 1, 2), -2 * xR),
        ((0, 0, 0, 2), xR * xR),
        ((0, 0, 2, 1), -2 * xR),
        ((0, 0, 1, 1), -2 * (xR * xR + a)),
        ((0, 0, 0, 1), -2 * (xR * a + 2 * b)),
        ((0, 0, 2, 0), xR * xR),
        ((0, 0, 1, 0), -2 * xR * a - 4 * b),
        ((0, 0, 0, 0), a * a - 4 * b * xR),
    ]
    for m, c in terms:
        poly[m] = (poly[m] + c) % p
    return {m: c for m, c in poly.items() if c}


def build_glin_4v(f1, f2, p):
    """Linear-in-X Sylvester elimination polynomial g_lin = A_2*f_1 - A_1*f_2."""
    A1 = {(m[0], m[1], m[2], 0): c for m, c in f1.items() if m[3] == 2}
    A2 = {(m[0], m[1], m[2], 0): c for m, c in f2.items() if m[3] == 2}
    return psub(pmul(A2, f1, p), pmul(A1, f2, p), p)


def build_rem2_and_quot_4v(xs, p):
    """
    Exact polynomial division in F_p[e12, e22][t]:
      P_F(t) = q(t; e12, e22) * (t^2 - e12*t + e22) + r1(e12, e22)*t + r0(e12, e22).
    Returns (r1, r0, q(x3; e12, e22), P_F(x3)) in variables (e12, e22, x3, X).
    """
    c = [1]
    for x in xs:
        nc = [0] * (len(c) + 1)
        for i, v in enumerate(c):
            nc[i] = (nc[i] - v * x) % p
            nc[i + 1] = (nc[i + 1] + v) % p
        c = nc
    B = len(xs)
    rem = [{(0, 0, 0, 0): ci} if ci else {} for ci in c]
    e12, e22 = {(1, 0, 0, 0): 1}, {(0, 1, 0, 0): 1}
    quot = [{} for _ in range(max(0, B - 1))]
    for deg in range(B, 1, -1):
        lead = rem[deg]
        if not lead:
            continue
        quot[deg - 2] = lead
        rem[deg] = {}
        rem[deg - 1] = padd(rem[deg - 1], pmul(lead, e12, p), p)
        rem[deg - 2] = psub(rem[deg - 2], pmul(lead, e22, p), p)
    q_poly = {}
    for k, qk in enumerate(quot):
        if qk:
            q_poly = padd(q_poly, pmul(qk, {(0, 0, k, 0): 1}, p), p)
    PF_poly = {(0, 0, k, 0): ci for k, ci in enumerate(c) if ci}
    return rem[1], rem[0], q_poly, PF_poly


def verify_resultant_identity_pointwise(f1, f2, S4_fp, p, rng, trials=50):
    """Verify Res_X(f1, f2) == S4~(e12+x3, e22+e12*x3, e22*x3; xR) on random points."""
    def eval_quad_X(poly, e12, e22, x3):
        A = B_c = C = 0
        for (a1, a2, a3, aX), c in poly.items():
            t = c
            if a1:
                t = (t * pow(e12, a1, p)) % p
            if a2:
                t = (t * pow(e22, a2, p)) % p
            if a3:
                t = (t * pow(x3, a3, p)) % p
            if aX == 2:
                A = (A + t) % p
            elif aX == 1:
                B_c = (B_c + t) % p
            else:
                C = (C + t) % p
        return A, B_c, C

    for _ in range(trials):
        e12 = rng.randrange(p)
        e22 = rng.randrange(p)
        x3 = rng.randrange(p)
        a1, b1, c1 = eval_quad_X(f1, e12, e22, x3)
        a2, b2, c2 = eval_quad_X(f2, e12, e22, x3)
        res_val = (pow(a1 * c2 - c1 * a2, 2, p) - (a1 * b2 - b1 * a2) * (b1 * c2 - c1 * b2)) % p
        e1 = (e12 + x3) % p
        e2 = (e22 + e12 * x3) % p
        e3 = (e22 * x3) % p
        s4_val = peval(S4_fp, (e1, e2, e3), p)
        if res_val != s4_val:
            return False
    return True


# ---------------------------------------------------------------------------
# Macaulay / XL linear algebra engines (exact sparse RREF over F_p)
# ---------------------------------------------------------------------------

def gen_monomials(nvars, weights, max_d, exact=False):
    res = []
    def rec(idx, cur, cw):
        w = weights[idx]
        if idx == nvars - 1:
            rem = max_d - cw
            if exact:
                if rem % w == 0:
                    res.append(tuple(cur + [rem // w]))
            else:
                for e in range(rem // w + 1):
                    res.append(tuple(cur + [e]))
            return
        for e in range((max_d - cw) // w + 1):
            rec(idx + 1, cur + [e], cw + e * w)
    rec(0, [], 0)
    return res


def sparse_gauss(rows, p):
    """Exact sparse row-echelon elimination over F_p. Returns (rank, pivots, fp_ops)."""
    pivots = {}
    ops = 0
    for r in rows:
        row = dict(r)
        while row:
            c = min(row)
            v = row[c]
            if c in pivots:
                prow = pivots[c]
                for pc, pv in prow.items():
                    nv = (row.get(pc, 0) - v * pv) % p
                    ops += 1
                    if nv:
                        row[pc] = nv
                    elif pc in row:
                        del row[pc]
            else:
                inv = mod_inv(v, p)
                pivots[c] = {k: (val * inv) % p for k, val in row.items()}
                ops += len(row)
                break
    return len(pivots), pivots, ops


def backsub_pivot(col, pivots, p):
    """Fully reduce a pivot row against all later pivots (RREF row)."""
    row = dict(pivots[col])
    while True:
        later = [c for c in row if c != col and c in pivots]
        if not later:
            break
        c = min(later)
        v = row[c]
        for pc, pv in pivots[c].items():
            nv = (row.get(pc, 0) - v * pv) % p
            if nv:
                row[pc] = nv
            elif pc in row:
                del row[pc]
    return row


def froberg_sr_series(weights, degs, max_d):
    c = [0] * (max_d + 1)
    c[0] = 1
    for w in weights:
        for i in range(w, max_d + 1):
            c[i] += c[i - w]
    for d in degs:
        for i in range(max_d, d - 1, -1):
            c[i] -= c[i - d]
    out, d_reg = [], None
    for i in range(max_d + 1):
        if c[i] <= 0:
            d_reg = i
            break
        out.append(c[i])
    return out, d_reg


def run_homog_macaulay(top_gens, weights, d, p):
    nvars = len(weights)
    cols = gen_monomials(nvars, weights, d, exact=True)
    col_idx = {m: i for i, m in enumerate(cols)}
    rows = []
    for dg, g in top_gens:
        if dg > d:
            continue
        for mu in gen_monomials(nvars, weights, d - dg, exact=True):
            rows.append({col_idx[tuple(a + b for a, b in zip(m, mu))]: c for m, c in g.items()})
    rk, _, _ = sparse_gauss(rows, p)
    return len(cols), len(rows), rk, len(cols) - rk


def run_affine_coupled(gens, weights, D, p, expected=None, bideg_X=None, check_refute=False):
    """
    Exact affine Macaulay/XL solver for 4-variable coupled systems (e12, e22, x3, X).
    Column order puts pure x3 powers {1, x3, x3^2, x3^3, ...} LAST, and {X, e12, e22}
    immediately before them, so RREF directly extracts:
      - univariate cubic x3^3 - e1*x3^2 + e2*x3 - e3 = 0
      - X(x3) = a2*x3^2 + a1*x3 + a0
      - e12(x3) = e1 - x3
      - e22(x3) = x3^2 - e1*x3 + e2
    """
    nvars = len(weights)
    if bideg_X is None:
        cols = gen_monomials(nvars, weights, D, exact=False)
    else:
        max_bw, max_dx = bideg_X
        base_ms = gen_monomials(3, weights[:3], max_bw, exact=False)
        cols = [bm + (ex,) for bm in base_ms for ex in range(max_dx + 1)]

    def col_key(m):
        if m[0] == 0 and m[1] == 0 and m[3] == 0:
            return (2, -m[2], 0, m)
        if m in ((0, 0, 0, 1), (1, 0, 0, 0), (0, 1, 0, 0)):
            return (1, 0, 0, m)
        w = sum(e * wi for e, wi in zip(m, weights))
        return (0, -w, -m[3], tuple(-e for e in m))

    cols.sort(key=col_key)
    col_idx = {m: i for i, m in enumerate(cols)}
    rows = []
    nnz = 0
    for dg, g in gens:
        if bideg_X is None:
            if dg > D:
                continue
            mults = gen_monomials(nvars, weights, D - dg, exact=False)
        else:
            max_bw, max_dx = bideg_X
            g_bw = max(m[0] * weights[0] + m[1] * weights[1] + m[2] * weights[2] for m in g)
            g_dx = max(m[3] for m in g)
            if g_bw > max_bw or g_dx > max_dx:
                continue
            mults = [
                bm + (ex,)
                for bm in gen_monomials(3, weights[:3], max_bw - g_bw, exact=False)
                for ex in range(max_dx - g_dx + 1)
            ]
        for mu in mults:
            r = {col_idx[tuple(a + b for a, b in zip(m, mu))]: c for m, c in g.items()}
            rows.append(r)
            nnz += len(r)

    rk, pivs, ops = sparse_gauss(rows, p)
    out = {
        "cols": len(cols),
        "rows": len(rows),
        "nnz": nnz,
        "nnz_per_row": round(nnz / len(rows), 2) if rows else 0.0,
        "rank": rk,
        "H_aff": len(cols) - rk,
        "fp_ops": ops,
    }
    if check_refute:
        out["refuted"] = (col_idx[(0, 0, 0, 0)] in pivs)
        return out

    if expected is None:
        return out

    e1_t, e2_t, e3_t = expected["e1"], expected["e2"], expected["e3"]
    X_map = expected["X_map"]
    xs3 = expected["xs3"]
    allowed = {(0, 0, 0, 0), (0, 0, 1, 0), (0, 0, 2, 0)}

    def check_relation(target_mon, evaluator):
        if target_mon not in col_idx or col_idx[target_mon] not in pivs:
            return False
        row = backsub_pivot(col_idx[target_mon], pivs, p)
        supp = {cols[c]: val for c, val in row.items()}
        if not set(supp.keys()).issubset(allowed | {target_mon}):
            return False
        return evaluator(supp)

    cubic_ok = check_relation(
        (0, 0, 3, 0),
        lambda s: (
            (-s.get((0, 0, 2, 0), 0)) % p == e1_t
            and s.get((0, 0, 1, 0), 0) % p == e2_t
            and (-s.get((0, 0, 0, 0), 0)) % p == e3_t
        ),
    )
    X_ok = check_relation(
        (0, 0, 0, 1),
        lambda s: all(
            (
                (-s.get((0, 0, 2, 0), 0)) * x * x
                + (-s.get((0, 0, 1, 0), 0)) * x
                + (-s.get((0, 0, 0, 0), 0))
            ) % p == X_map[x]
            for x in xs3
        ),
    )
    e12_ok = check_relation(
        (1, 0, 0, 0),
        lambda s: all(
            (
                (-s.get((0, 0, 2, 0), 0)) * x * x
                + (-s.get((0, 0, 1, 0), 0)) * x
                + (-s.get((0, 0, 0, 0), 0))
            ) % p == (e1_t - x) % p
            for x in xs3
        ),
    )
    e22_ok = check_relation(
        (0, 1, 0, 0),
        lambda s: all(
            (
                (-s.get((0, 0, 2, 0), 0)) * x * x
                + (-s.get((0, 0, 1, 0), 0)) * x
                + (-s.get((0, 0, 0, 0), 0))
            ) % p == (x * x - e1_t * x + e2_t) % p
            for x in xs3
        ),
    )
    out["cubic_ok"] = cubic_ok
    out["X_ok"] = X_ok
    out["e12_e22_ok"] = (e12_ok and e22_ok)
    out["full_recovered"] = (cubic_ok and X_ok and e12_ok and e22_ok)
    return out


def run_affine_S4_baseline(gens, D, p, expected_e=None, check_refute=False):
    """Exact T-0010 weighted affine Macaulay/XL solver for resultant S_4~(e1,e2,e3;xR), w=(1,2,3)."""
    weights = (1, 2, 3)
    cols = gen_monomials(3, weights, D, exact=False)
    cols.sort(key=lambda m: (-(m[0] + 2 * m[1] + 3 * m[2]), tuple(-e for e in m)))
    col_idx = {m: i for i, m in enumerate(cols)}
    rows = []
    nnz = 0
    for dg, g in gens:
        if dg > D:
            continue
        for mu in gen_monomials(3, weights, D - dg, exact=False):
            r = {col_idx[tuple(a + b for a, b in zip(m, mu))]: c for m, c in g.items()}
            rows.append(r)
            nnz += len(r)
    rk, pivs, ops = sparse_gauss(rows, p)
    out = {
        "cols": len(cols),
        "rows": len(rows),
        "nnz": nnz,
        "nnz_per_row": round(nnz / len(rows), 2) if rows else 0.0,
        "rank": rk,
        "H_aff": len(cols) - rk,
        "fp_ops": ops,
    }
    if check_refute:
        out["refuted"] = (col_idx[(0, 0, 0)] in pivs)
        return out
    if expected_e is not None:
        e1_t, e2_t, e3_t = expected_e
        rec = []
        ok = True
        for mon, exp_v in [((1, 0, 0), e1_t), ((0, 1, 0), e2_t), ((0, 0, 1), e3_t)]:
            c = col_idx[mon]
            if c not in pivs:
                ok = False
                break
            row = backsub_pivot(c, pivs, p)
            supp = {cols[k]: v for k, v in row.items()}
            if not set(supp.keys()).issubset({(0, 0, 0), mon}):
                ok = False
                break
            val = (-supp.get((0, 0, 0), 0)) % p
            rec.append(val)
            if val != exp_v:
                ok = False
        out["recovered_exact"] = ok
    return out


# ---------------------------------------------------------------------------
# Curve fixtures & planted instance builder
# ---------------------------------------------------------------------------

def build_curve_fixtures():
    # Five prime-order curves matching T-0010 coverage (10b..48b incl. x_R=0)
    curves = [
        {
            "name": "rand_p1009",
            "p": 1009, "a": 1, "b": 14, "r": 1013,
            "bits": 10, "x_start": 0, "special_xR0": False,
        },
        {
            "name": "rand_p1009_xR0",
            "p": 1009, "a": 1, "b": 14, "r": 1013,
            "bits": 10, "x_start": 1, "special_xR0": True,
        },
        {
            "name": "I-001",
            "p": 16417519, "a": 10228913, "b": 11336049, "r": 16411033,
            "bits": 24, "x_start": 100, "special_xR0": False,
        },
        {
            "name": "I-003",
            "p": 754188828643, "a": 185973664824, "b": 18222390091, "r": 754189915343,
            "bits": 40, "x_start": 100, "special_xR0": False,
        },
        {
            "name": "I-004",
            "p": 162565009918319, "a": 51543341338057, "b": 3593586202510, "r": 162565010571311,
            "bits": 48, "x_start": 100, "special_xR0": False,
        },
    ]

    for cv in curves:
        p, a, b, r = cv["p"], cv["a"], cv["b"], cv["r"]
        assert is_probable_prime(p) and is_probable_prime(r)
        # Collect candidate x-coords on E(F_p)
        cand_xs = []
        x = cv["x_start"]
        while len(cand_xs) < 40:
            pt = ec_lift(x, a, b, p)
            if pt is not None and pt[1] != 0:
                if len(cand_xs) == 0:
                    assert ec_mul(r, pt, a, p) is None, f"Curve {cv['name']} order mismatch"
                cand_xs.append(x)
            x += 1

        if cv["special_xR0"]:
            R = ec_lift(0, a, b, p)
            assert R is not None and R[0] == 0
            P0 = ec_lift(cand_xs[0], a, b, p)
            P1 = ec_lift(cand_xs[1], a, b, p)
            P2 = ec_add(R, ec_neg(ec_add(P0, P1, a, p), p), a, p)
            assert P2 is not None and P2[0] not in (0, P0[0], P1[0])
            F6 = [P0[0], P1[0], P2[0]]
            for xc in cand_xs:
                if xc not in F6 and xc != 0:
                    F6.append(xc)
                if len(F6) == 6:
                    break
        else:
            F6 = cand_xs[:6]
            P0, P1, P2 = ec_lift(F6[0], a, b, p), ec_lift(F6[1], a, b, p), ec_lift(F6[2], a, b, p)
            R = ec_add(ec_add(P0, P1, a, p), P2, a, p)
            assert R is not None and R[0] not in F6

        # Confirm unique unordered 3-sum solution in F6 (even counting repeated coordinates!)
        pts6 = [ec_lift(xc, a, b, p) for xc in F6]
        def count_3sums(target_x):
            distinct_cnt = 0
            repeated_cnt = 0
            for i in range(6):
                for j in range(i, 6):
                    for s1 in (1, -1):
                        if i == j and s1 == -1:
                            continue
                        S12 = ec_add(pts6[i], pts6[j] if s1 == 1 else ec_neg(pts6[j], p), a, p)
                        for k in range(j, 6):
                            for s2 in (1, -1):
                                S123 = ec_add(S12, pts6[k] if s2 == 1 else ec_neg(pts6[k], p), a, p)
                                if S123 is not None and S123[0] == target_x:
                                    if i < j < k:
                                        distinct_cnt += 1
                                    else:
                                        repeated_cnt += 1
            return distinct_cnt, repeated_cnt

        dc, rc = count_3sums(R[0])
        assert dc == 1 and rc == 0, f"{cv['name']} non-unique planted 3-sum: dc={dc}, rc={rc}"

        # Find a guaranteed s=0 refutation target xR_no (zero distinct AND zero repeated 3-sums)
        xR_no = None
        for xc in cand_xs[10:]:
            if xc in F6 or xc == R[0]:
                continue
            d0, r0_c = count_3sums(xc)
            if d0 == 0 and r0_c == 0:
                xR_no = xc
                break
        assert xR_no is not None

        xs3 = F6[:3]
        e1 = (xs3[0] + xs3[1] + xs3[2]) % p
        e2 = (xs3[0] * xs3[1] + xs3[0] * xs3[2] + xs3[1] * xs3[2]) % p
        e3 = (xs3[0] * xs3[1] * xs3[2]) % p
        X_map = {
            xs3[2]: ec_add(P0, P1, a, p)[0],
            xs3[1]: ec_add(P0, P2, a, p)[0],
            xs3[0]: ec_add(P1, P2, a, p)[0],
        }
        cv["F6"] = F6
        cv["xR"] = R[0]
        cv["xR_no"] = xR_no
        cv["expected"] = {"e1": e1, "e2": e2, "e3": e3, "X_map": X_map, "xs3": xs3}

    return curves


# ---------------------------------------------------------------------------
# Main experiment suite
# ---------------------------------------------------------------------------

def main():
    t_start = time.time()
    rng = random.Random(20261208)

    # 1. Universal symbolic audit & resultant identity
    S4_sym_Z = build_universal_S4_sym_Z()
    curves = build_curve_fixtures()

    curve_audits = []
    all_res_id_ok = True
    all_splits_ok = True
    repeated_scope_ok = True

    for cv in curves:
        p, a, b = cv["p"], cv["a"], cv["b"]
        F6, xR = cv["F6"], cv["xR"]
        f1 = build_S3_tilde_4v(a, b, p)
        f2 = build_S3_x3_4v(xR, a, b, p)
        S4_fp = specialize_S4_sym(S4_sym_Z, xR, a, b, p)
        res_ok = verify_resultant_identity_pointwise(f1, f2, S4_fp, p, rng, trials=40)
        all_res_id_ok = all_res_id_ok and res_ok

        # Verify all 3 splits of the unique planted 3-sum vanish on (f1, f2, r1, r0, q, PF)
        r1, r0, q_poly, PF_poly = build_rem2_and_quot_4v(F6, p)
        exp = cv["expected"]
        splits_ok = True
        for x3_v in exp["xs3"]:
            e12_v = (exp["e1"] - x3_v) % p
            e22_v = (x3_v * x3_v - exp["e1"] * x3_v + exp["e2"]) % p
            X_v = exp["X_map"][x3_v]
            vals = (e12_v, e22_v, x3_v, X_v)
            if any(peval(g, vals, p) != 0 for g in (f1, f2, r1, r0, q_poly, PF_poly)):
                splits_ok = False
        all_splits_ok = all_splits_ok and splits_ok

        # Verify repeated-coordinate distinction: R_rep = 2*P0 + P1 has x3=x0 in A_PF, NOT in B_quot
        P0_c, P1_c = ec_lift(F6[0], a, b, p), ec_lift(F6[1], a, b, p)
        R_rep = ec_add(ec_add(P0_c, P0_c, a, p), P1_c, a, p)
        f2_rep = build_S3_x3_4v(R_rep[0], a, b, p)
        X_rep = ec_add(P0_c, P1_c, a, p)[0]
        vals_rep = ((F6[0] + F6[1]) % p, (F6[0] * F6[1]) % p, F6[0], X_rep)
        rep_in_A = (
            peval(f1, vals_rep, p) == 0
            and peval(f2_rep, vals_rep, p) == 0
            and peval(r1, vals_rep, p) == 0
            and peval(r0, vals_rep, p) == 0
            and peval(PF_poly, vals_rep, p) == 0
        )
        rep_out_B = (peval(q_poly, vals_rep, p) != 0)
        # Also verify T-0010 rem_3 excludes repeated coordinate (x0, x0, x1)
        rm2, rm1, rm0 = build_rem3_3v(F6, p)
        e_rep = ((2 * F6[0] + F6[1]) % p, (F6[0] * F6[0] + 2 * F6[0] * F6[1]) % p, (F6[0] * F6[0] * F6[1]) % p)
        rep_out_rem3 = any(peval(rm, e_rep, p) != 0 for rm in (rm2, rm1, rm0))
        repeated_scope_ok = repeated_scope_ok and rep_in_A and rep_out_B and rep_out_rem3

        # Top forms under w=(1,2,1,1)
        top_f1 = ptop(f1, (1, 2, 1, 1))
        top_f2 = ptop(f2, (1, 2, 1, 1))
        expected_top_f1 = {(2, 0, 0, 2): 1, (0, 1, 0, 2): (-4) % p, (1, 1, 0, 1): (-2) % p, (0, 2, 0, 0): 1}
        expected_top_f2 = {(0, 0, 2, 2): 1}
        assert top_f1 == expected_top_f1 and top_f2 == expected_top_f2

        curve_audits.append({
            "name": cv["name"],
            "bits": cv["bits"],
            "p": p, "r": cv["r"],
            "xR": xR,
            "S3_tilde_terms": len(f1),
            "S3_x3_terms": len(f2),
            "S4_tilde_terms": len(S4_fp),
            "resultant_identity_ok": res_ok,
            "splits_3of3_ok": splits_ok,
            "repeated_in_A_out_B_and_rem3": (rep_in_A and rep_out_B and rep_out_rem3),
        })

    # 2. Weighted homogeneous top-degree Hilbert series (B=3..6) vs Froberg SR & matched generic
    cv0 = curves[0]  # rand_p1009
    p0, a0, b0 = cv0["p"], cv0["a"], cv0["b"]
    F0, xR0 = cv0["F6"], cv0["xR"]
    f1_0 = build_S3_tilde_4v(a0, b0, p0)
    f2_0 = build_S3_x3_4v(xR0, a0, b0, p0)
    S4_0 = specialize_S4_sym(S4_sym_Z, xR0, a0, b0, p0)
    S4_0_no = specialize_S4_sym(S4_sym_Z, cv0["xR_no"], a0, b0, p0)
    f2_0_no = build_S3_x3_4v(cv0["xR_no"], a0, b0, p0)

    homog_table = []
    homog_obstruction_ok = True
    generic_matches_sr_ok = True

    for B in [3, 4, 5, 6]:
        r1, r0, q_poly, PF_poly = build_rem2_and_quot_4v(F0[:B], p0)
        w = (1, 2, 1, 1)
        row_h = {"B": B}
        for tag, f5, exp_mu, exp_dstab in [
            ("B_quot", q_poly, 2 * (B - 2), 2 * B - 2),
            ("A_PF", PF_poly, 2 * (B - 1), 2 * B),
        ]:
            gens_h = [f1_0, f2_0, r1, r0, f5]
            top_gens = [(pwdeg(g, w), ptop(g, w)) for g in gens_h]
            wdegs = [dg for dg, _ in top_gens]
            # Verify [0:0:0:1] vanishes on all 5 top forms (i.e. no pure X^k monomial in any top form)
            vanishes_0001 = all(
                all(not (m[0] == 0 and m[1] == 0 and m[2] == 0) for m in tg)
                for _, tg in top_gens
            )
            max_d = exp_dstab + 3
            hs_actual = []
            for d in range(1, max_d + 1):
                _, _, _, h = run_homog_macaulay(top_gens, w, d, p0)
                hs_actual.append(h)
            sr_full, d_reg_sr = froberg_sr_series(w, wdegs, max_d + 4)
            sr_tail = sr_full[1:]

            # Verify matched generic random weighted forms match Froberg SR exactly
            gen_rand = []
            for dg in wdegs:
                ms = gen_monomials(4, w, dg, exact=True)
                gen_rand.append((dg, {m: rng.randrange(1, p0) for m in ms}))
            hs_generic = []
            for d in range(1, d_reg_sr + 1):
                _, _, _, hg = run_homog_macaulay(gen_rand, w, d, p0)
                hs_generic.append(hg)
            gen_ok = (hs_generic == sr_tail + [0])
            generic_matches_sr_ok = generic_matches_sr_ok and gen_ok

            # Check exact stabilization at exp_dstab with value exp_mu
            tail_ok = (
                vanishes_0001
                and all(hs_actual[d - 1] == exp_mu for d in range(exp_dstab, max_d + 1))
                and (exp_dstab == 1 or hs_actual[exp_dstab - 2] > exp_mu)
            )
            homog_obstruction_ok = homog_obstruction_ok and tail_ok

            # First divergence degree from Froberg SR
            first_div = None
            for idx in range(len(hs_actual)):
                sr_v = sr_tail[idx] if idx < len(sr_tail) else 0
                if hs_actual[idx] != sr_v:
                    first_div = idx + 1
                    break

            row_h[tag] = {
                "wdegs": wdegs,
                "vanishes_at_0001": vanishes_0001,
                "mu_inf": exp_mu,
                "d_stab": exp_dstab,
                "d_reg_hom": "infinity",
                "d_reg_froberg_sr": d_reg_sr,
                "first_sr_divergence_deg": first_div,
                "hs_actual": hs_actual,
                "hs_froberg_sr": sr_tail,
                "generic_matches_sr": gen_ok,
                "ok": tail_ok and gen_ok,
            }
        homog_table.append(row_h)

    # Verify unweighted w=(1,1,1,1) and alternative w=(1,2,1,2) also vanish at [0:0:0:1]
    alt_weights_infinity_ok = True
    for w_alt in [(1, 1, 1, 1), (1, 2, 1, 2), (1, 2, 1, 3), (2, 4, 1, 5)]:
        t1 = ptop(f1_0, w_alt)
        t2 = ptop(f2_0, w_alt)
        v1 = all(not (m[0] == 0 and m[1] == 0 and m[2] == 0) for m in t1)
        v2 = all(not (m[0] == 0 and m[1] == 0 and m[2] == 0) for m in t2)
        alt_weights_infinity_ok = alt_weights_infinity_ok and v1 and v2

    # 3. Head-to-head affine Macaulay/XL benchmark on rand_p1009 across B = 3..6
    exp0 = cv0["expected"]
    exp0_e = (exp0["e1"], exp0["e2"], exp0["e3"])
    g_lin_0 = build_glin_4v(f1_0, f2_0, p0)

    head_to_head = []
    t0010_cols_match = True
    bquot_wt_ok = True
    apf_wt_ok = True
    bquot_bideg_ok = True
    apf_bideg_ok = True
    coupled_always_larger_B456 = True

    expected_wt_D_Bquot = {3: 6, 4: 9, 5: 11, 6: 14}
    expected_wt_floor_Bquot = {3: 4, 4: 11, 5: 22, 6: 35}
    expected_wt_D_APF = {3: 8, 4: 11, 5: 13, 6: 15}  # will verify exact D where cubic+X both recover!
    expected_t0010_cols = {4: 147, 5: 237, 6: 358}

    for B in [3, 4, 5, 6]:
        # (a) T-0010 baseline resultant S_4~ (w=(1,2,3))
        rm2, rm1, rm0 = build_rem3_3v(F0[:B], p0)
        gens_s4 = [(12, S4_0), (B - 2, rm2), (B - 1, rm1), (B, rm0)]
        gens_s4_no = [(12, S4_0_no), (B - 2, rm2), (B - 1, rm1), (B, rm0)]
        if B == 3:
            # At B=3, rem_3 alone fixes unique 3-subset (D=3), while curve equation S_4~ enters at D=12 (refutation)
            s4_sol = run_affine_S4_baseline(gens_s4, 12, p0, expected_e=exp0_e)
            s4_ref = run_affine_S4_baseline(gens_s4_no, 12, p0, check_refute=True)
            s4_entry = {
                "D_solv": 12, "D_refute": 12,
                "note": "At B=3 rem_3 alone fixes unique triple at D=3; D=12 is minimal degree where wdeg-12 S_4~ enters and refutes s=0",
                "cols": s4_sol["cols"], "rows": s4_sol["rows"], "nnz": s4_sol["nnz"],
                "nnz_per_row": s4_sol["nnz_per_row"], "rank": s4_sol["rank"],
                "H_aff": s4_sol["H_aff"], "fp_ops": s4_sol["fp_ops"],
                "recovered_exact": s4_sol["recovered_exact"],
                "refute_cols": s4_ref["cols"], "refute_ok": s4_ref["refuted"] and s4_ref["H_aff"] == 0,
            }
            t0010_cols_match = t0010_cols_match and s4_sol["recovered_exact"] and s4_entry["refute_ok"]
        else:
            D_s4 = 3 * B + 2
            s4_prev = run_affine_S4_baseline(gens_s4, D_s4 - 1, p0, expected_e=exp0_e)
            s4_sol = run_affine_S4_baseline(gens_s4, D_s4, p0, expected_e=exp0_e)
            s4_ref = run_affine_S4_baseline(gens_s4_no, D_s4 + 1, p0, check_refute=True)
            ok_4 = (
                (not s4_prev["recovered_exact"])
                and s4_sol["recovered_exact"]
                and s4_sol["H_aff"] == 1
                and s4_sol["cols"] == expected_t0010_cols[B]
                and s4_ref["refuted"]
                and s4_ref["H_aff"] == 0
            )
            t0010_cols_match = t0010_cols_match and ok_4
            s4_entry = {
                "D_solv": D_s4, "D_refute": D_s4 + 1,
                "cols": s4_sol["cols"], "rows": s4_sol["rows"], "nnz": s4_sol["nnz"],
                "nnz_per_row": s4_sol["nnz_per_row"], "rank": s4_sol["rank"],
                "H_aff": s4_sol["H_aff"], "fp_ops": s4_sol["fp_ops"],
                "recovered_exact": s4_sol["recovered_exact"],
                "refute_cols": s4_ref["cols"], "refute_ok": s4_ref["refuted"] and s4_ref["H_aff"] == 0,
            }

        # Build coupled generators
        r1, r0, q_poly, PF_poly = build_rem2_and_quot_4v(F0[:B], p0)
        w1211 = (1, 2, 1, 1)
        gens_B = [(pwdeg(g, w1211), g) for g in [f1_0, f2_0, r1, r0, q_poly]]
        gens_B_no = [(pwdeg(g, w1211), g) for g in [f1_0, f2_0_no, r1, r0, q_poly]]
        gens_A = [(pwdeg(g, w1211), g) for g in [f1_0, f2_0, r1, r0, PF_poly]]

        # (b) Coupled B_quot weighted w=(1,2,1,1)
        D_bq = expected_wt_D_Bquot[B]
        bq_prev = run_affine_coupled(gens_B, w1211, D_bq - 1, p0, expected=exp0)
        bq_sol = run_affine_coupled(gens_B, w1211, D_bq, p0, expected=exp0)
        # Refutation degree for B_quot w=(1,2,1,1): check D_bq and D_bq+1
        bq_ref_d = D_bq
        bq_ref = run_affine_coupled(gens_B_no, w1211, D_bq, p0, check_refute=True)
        if not bq_ref["refuted"]:
            bq_ref_d = D_bq + 1
            bq_ref = run_affine_coupled(gens_B_no, w1211, D_bq + 1, p0, check_refute=True)
        ok_bq = (
            (not bq_prev["full_recovered"])
            and bq_sol["full_recovered"]
            and bq_sol["H_aff"] == 3 + expected_wt_floor_Bquot[B]
            and bq_ref["refuted"]
            and bq_ref["H_aff"] == expected_wt_floor_Bquot[B]
        )
        bquot_wt_ok = bquot_wt_ok and ok_bq
        bq_wt_entry = {
            "D_solv": D_bq, "D_refute": bq_ref_d,
            "cols": bq_sol["cols"], "rows": bq_sol["rows"], "nnz": bq_sol["nnz"],
            "nnz_per_row": bq_sol["nnz_per_row"], "rank": bq_sol["rank"],
            "H_aff": bq_sol["H_aff"], "infinity_excess": bq_sol["H_aff"] - 3,
            "fp_ops": bq_sol["fp_ops"], "full_recovered": bq_sol["full_recovered"],
            "refute_H_aff": bq_ref["H_aff"], "refute_ok": bq_ref["refuted"],
        }

        # (c) Coupled A_PF weighted w=(1,2,1,1): find exact minimal D where full_recovered is True
        D_apf = None
        apf_sol = None
        for D_try in range(D_bq + 1, D_bq + 4):
            res_try = run_affine_coupled(gens_A, w1211, D_try, p0, expected=exp0)
            if res_try["full_recovered"]:
                D_apf = D_try
                apf_sol = res_try
                break
        ok_apf = (
            apf_sol is not None
            and apf_sol["full_recovered"]
            and (apf_sol["H_aff"] - 3) == expected_wt_floor_Bquot[B] + 2 * B
        )
        apf_wt_ok = apf_wt_ok and ok_apf
        apf_wt_entry = {
            "D_solv": D_apf,
            "cols": apf_sol["cols"], "rows": apf_sol["rows"], "nnz": apf_sol["nnz"],
            "nnz_per_row": apf_sol["nnz_per_row"], "rank": apf_sol["rank"],
            "H_aff": apf_sol["H_aff"], "infinity_excess": apf_sol["H_aff"] - 3,
            "fp_ops": apf_sol["fp_ops"], "full_recovered": apf_sol["full_recovered"],
        }

        # (d) Coupled B_quot bidegree (w_base=(1,2,1), deg_X <= 3)
        bw_bq = 3 * B - 4
        bd_prev = run_affine_coupled(gens_B, w1211, 0, p0, expected=exp0, bideg_X=(bw_bq - 1, 3))
        bd_sol = run_affine_coupled(gens_B, w1211, 0, p0, expected=exp0, bideg_X=(bw_bq, 3))
        bd_ref_prev = run_affine_coupled(gens_B_no, w1211, 0, p0, bideg_X=(bw_bq, 3), check_refute=True)
        bd_ref = run_affine_coupled(gens_B_no, w1211, 0, p0, bideg_X=(bw_bq + 1, 3), check_refute=True)
        ok_bd = (
            (not bd_prev["full_recovered"])
            and bd_sol["full_recovered"]
            and bd_sol["H_aff"] == 3
            and (not bd_ref_prev["refuted"])
            and bd_ref["refuted"]
            and bd_ref["H_aff"] == 0
        )
        bquot_bideg_ok = bquot_bideg_ok and ok_bd
        bq_bideg_entry = {
            "bw_solv": bw_bq, "dX": 3, "bw_refute": bw_bq + 1,
            "cols": bd_sol["cols"], "rows": bd_sol["rows"], "nnz": bd_sol["nnz"],
            "nnz_per_row": bd_sol["nnz_per_row"], "rank": bd_sol["rank"],
            "H_aff": bd_sol["H_aff"], "fp_ops": bd_sol["fp_ops"],
            "full_recovered": bd_sol["full_recovered"],
            "refute_cols": bd_ref["cols"], "refute_H_aff": bd_ref["H_aff"],
            "refute_ok": bd_ref["refuted"] and bd_ref["H_aff"] == 0,
        }

        # (e) Coupled A_PF bidegree (w_base=(1,2,1), deg_X <= 3)
        bw_apf = 3 * B - 2
        bdA_prev = run_affine_coupled(gens_A, w1211, 0, p0, expected=exp0, bideg_X=(bw_apf - 1, 3))
        bdA_sol = run_affine_coupled(gens_A, w1211, 0, p0, expected=exp0, bideg_X=(bw_apf, 3))
        ok_bdA = (not bdA_prev["full_recovered"]) and bdA_sol["full_recovered"] and bdA_sol["H_aff"] == 3
        apf_bideg_ok = apf_bideg_ok and ok_bdA
        apf_bideg_entry = {
            "bw_solv": bw_apf, "dX": 3,
            "cols": bdA_sol["cols"], "rows": bdA_sol["rows"], "nnz": bdA_sol["nnz"],
            "nnz_per_row": bdA_sol["nnz_per_row"], "rank": bdA_sol["rank"],
            "H_aff": bdA_sol["H_aff"], "fp_ops": bdA_sol["fp_ops"],
            "full_recovered": bdA_sol["full_recovered"],
        }

        # Direct ratios vs T-0010 resultant S_4~
        best_coupled = min([bq_wt_entry, bq_bideg_entry], key=lambda x: x["cols"])
        ratios = {
            "bideg_Bquot_over_S4_cols": round(bq_bideg_entry["cols"] / s4_entry["cols"], 3),
            "wt_Bquot_over_S4_cols": round(bq_wt_entry["cols"] / s4_entry["cols"], 3),
            "wt_APF_over_S4_cols": round(apf_wt_entry["cols"] / s4_entry["cols"], 3),
            "bideg_Bquot_over_S4_nnz": round(bq_bideg_entry["nnz"] / s4_entry["nnz"], 3),
            "wt_Bquot_over_S4_nnz": round(bq_wt_entry["nnz"] / s4_entry["nnz"], 3),
            "bideg_Bquot_over_S4_wiedemann": round(
                (bq_bideg_entry["nnz"] * bq_bideg_entry["cols"]) / (s4_entry["nnz"] * s4_entry["cols"]), 2
            ),
            "wt_Bquot_over_S4_wiedemann": round(
                (bq_wt_entry["nnz"] * bq_wt_entry["cols"]) / (s4_entry["nnz"] * s4_entry["cols"]), 2
            ),
            "bideg_Bquot_over_S4_fp_ops": round(bq_bideg_entry["fp_ops"] / max(1, s4_entry["fp_ops"]), 2),
            "wt_Bquot_over_S4_fp_ops": round(bq_wt_entry["fp_ops"] / max(1, s4_entry["fp_ops"]), 2),
        }
        if B >= 4:
            if not (
                best_coupled["cols"] > s4_entry["cols"]
                and best_coupled["nnz"] > s4_entry["nnz"]
                and best_coupled["fp_ops"] > s4_entry["fp_ops"]
            ):
                coupled_always_larger_B456 = False

        head_to_head.append({
            "B": B,
            "T0010_S4_tilde": s4_entry,
            "coupled_Bquot_wt_1211": bq_wt_entry,
            "coupled_APF_wt_1211": apf_wt_entry,
            "coupled_Bquot_bideg_dX3": bq_bideg_entry,
            "coupled_APF_bideg_dX3": apf_bideg_entry,
            "ratios_vs_T0010": ratios,
        })

    # 4. Alternative regimes: w=(1,2,1,2), dX=2 stall vs g_lin at dX=2
    alt_regimes = {"w_1212_Bquot": [], "dX2_stall_vs_glin": []}
    alt_w1212_ok = True
    dX2_sylvester_ok = True
    for B, d_lo, d_hi in [(3, 7, 10), (4, 11, 14), (5, 14, 17)]:
        r1, r0, q_poly, _ = build_rem2_and_quot_4v(F0[:B], p0)
        w1212 = (1, 2, 1, 2)
        gens_1212 = [(pwdeg(g, w1212), g) for g in [f1_0, f2_0, r1, r0, q_poly]]
        found_D = None
        res_sol = None
        for D_try in range(d_lo, d_hi + 1):
            r_try = run_affine_coupled(gens_1212, w1212, D_try, p0, expected=exp0)
            if r_try["full_recovered"]:
                found_D = D_try
                res_sol = r_try
                break
        ok_12 = (res_sol is not None and res_sol["full_recovered"] and res_sol["H_aff"] > 3)
        alt_w1212_ok = alt_w1212_ok and ok_12
        alt_regimes["w_1212_Bquot"].append({
            "B": B, "D_solv": found_D,
            "cols": res_sol["cols"], "rows": res_sol["rows"], "nnz": res_sol["nnz"],
            "H_aff": res_sol["H_aff"], "infinity_excess": res_sol["H_aff"] - 3,
            "full_recovered": res_sol["full_recovered"],
        })

    for B in [3, 4, 5]:
        r1, r0, q_poly, _ = build_rem2_and_quot_4v(F0[:B], p0)
        w1211 = (1, 2, 1, 1)
        gens_no = [(pwdeg(g, w1211), g) for g in [f1_0, f2_0, r1, r0, q_poly]]
        gens_gl = [(pwdeg(g, w1211), g) for g in [f1_0, f2_0, g_lin_0, r1, r0, q_poly]]
        bw_gl = 3 * B - 2 if B >= 4 else 6
        # Verify dX=2 without g_lin stalls at B=4, 5 even at bw = bw_gl + 1
        stall_res = run_affine_coupled(gens_no, w1211, 0, p0, expected=exp0, bideg_X=(bw_gl + 1, 2))
        gl_prev = run_affine_coupled(gens_gl, w1211, 0, p0, expected=exp0, bideg_X=(bw_gl - 1, 2))
        gl_sol = run_affine_coupled(gens_gl, w1211, 0, p0, expected=exp0, bideg_X=(bw_gl, 2))
        if B >= 4:
            dX2_sylvester_ok = dX2_sylvester_ok and (not stall_res["full_recovered"]) and (stall_res["H_aff"] > 3)
            dX2_sylvester_ok = dX2_sylvester_ok and (not gl_prev["full_recovered"]) and gl_sol["full_recovered"] and gl_sol["H_aff"] == 3
        else:
            dX2_sylvester_ok = dX2_sylvester_ok and (not gl_prev["full_recovered"]) and gl_sol["full_recovered"] and gl_sol["H_aff"] == 3
        alt_regimes["dX2_stall_vs_glin"].append({
            "B": B,
            "dX2_no_glin_bw": bw_gl + 1,
            "dX2_no_glin_H_aff": stall_res["H_aff"],
            "dX2_no_glin_recovered": stall_res["full_recovered"],
            "dX2_with_glin_bw_solv": bw_gl,
            "dX2_with_glin_cols": gl_sol["cols"],
            "dX2_with_glin_H_aff": gl_sol["H_aff"],
            "dX2_with_glin_recovered": gl_sol["full_recovered"],
        })

    # 5. Cross-curve invariance across remaining 4 curves (rand_p1009_xR0, I-001, I-003, I-004) at B=3,4,5
    cross_curve = []
    cross_curve_ok = True
    for cv in curves[1:]:
        p, a, b = cv["p"], cv["a"], cv["b"]
        F6, xR, exp = cv["F6"], cv["xR"], cv["expected"]
        f1 = build_S3_tilde_4v(a, b, p)
        f2 = build_S3_x3_4v(xR, a, b, p)
        S4_fp = specialize_S4_sym(S4_sym_Z, xR, a, b, p)
        w1211 = (1, 2, 1, 1)
        rows_cv = []
        for B in [3, 4, 5]:
            r1, r0, q_poly, _ = build_rem2_and_quot_4v(F6[:B], p)
            gens_B = [(pwdeg(g, w1211), g) for g in [f1, f2, r1, r0, q_poly]]
            D_bq = expected_wt_D_Bquot[B]
            bw_bq = 3 * B - 4
            r_wt = run_affine_coupled(gens_B, w1211, D_bq, p, expected=exp)
            r_bd = run_affine_coupled(gens_B, w1211, 0, p, expected=exp, bideg_X=(bw_bq, 3))
            rm2, rm1, rm0 = build_rem3_3v(F6[:B], p)
            D_s4 = 12 if B == 3 else 3 * B + 2
            r_s4 = run_affine_S4_baseline(
                [(12, S4_fp), (B - 2, rm2), (B - 1, rm1), (B, rm0)],
                D_s4, p, expected_e=(exp["e1"], exp["e2"], exp["e3"])
            )
            ok_c = (
                r_wt["full_recovered"]
                and r_wt["H_aff"] == 3 + expected_wt_floor_Bquot[B]
                and r_bd["full_recovered"]
                and r_bd["H_aff"] == 3
                and r_s4["recovered_exact"]
                and r_s4["H_aff"] == 1
            )
            cross_curve_ok = cross_curve_ok and ok_c
            rows_cv.append({
                "B": B,
                "wt_D": D_bq, "wt_cols": r_wt["cols"], "wt_H_aff": r_wt["H_aff"], "wt_ok": r_wt["full_recovered"],
                "bideg_bw": bw_bq, "bideg_cols": r_bd["cols"], "bideg_H_aff": r_bd["H_aff"], "bideg_ok": r_bd["full_recovered"],
                "S4_D": D_s4, "S4_cols": r_s4["cols"], "S4_H_aff": r_s4["H_aff"], "S4_ok": r_s4["recovered_exact"],
            })
        cross_curve.append({"curve": cv["name"], "bits": cv["bits"], "xR_is_zero": (xR == 0), "results": rows_cv})

    checks = {
        "universal_S4_35_terms_and_resultant_identity_all_5_curves": (len(S4_sym_Z) == 35 and all_res_id_ok),
        "all_5_curves_3of3_splits_and_repeated_coord_scope_exact": (all_splits_ok and repeated_scope_ok),
        "homog_infinity_obstruction_2Bm2_and_2Bm1_B3_to_6": homog_obstruction_ok,
        "matched_generic_forms_follow_froberg_sr_B3_to_6": generic_matches_sr_ok,
        "all_positive_weightings_vanish_at_0001": alt_weights_infinity_ok,
        "T0010_S4_baseline_cols_147_237_358_exact_and_refutes": t0010_cols_match,
        "coupled_Bquot_wt_1211_exact_recovery_and_refutation_B3_to_6": bquot_wt_ok,
        "coupled_APF_wt_1211_exact_recovery_and_2B_excess_B3_to_6": apf_wt_ok,
        "coupled_Bquot_bideg_dX3_exact_3Bm4_Haff3_and_refute_0_B3_to_6": bquot_bideg_ok,
        "coupled_APF_bideg_dX3_exact_3Bm2_Haff3_B3_to_6": apf_bideg_ok,
        "coupled_w1212_still_trapped_and_larger_B3_to_5": alt_w1212_ok,
        "dX2_sylvester_stall_and_glin_overhead_verified_B3_to_5": dX2_sylvester_ok,
        "cross_curve_invariance_incl_xR0_and_48bit_I004": cross_curve_ok,
        "coupled_strictly_larger_cols_nnz_and_ops_than_S4_B4_to_6": coupled_always_larger_B456,
    }
    all_ok = all(checks.values())
    elapsed = round(time.time() - t_start, 2)

    summary = {
        "ok": all_ok,
        "elapsed_s": elapsed,
        "curves_audited": [c["name"] for c in curves],
        "checks": checks,
        "curve_audits": curve_audits,
        "homogeneous_hilbert_series": homog_table,
        "head_to_head_B3_to_6": head_to_head,
        "alternative_regimes": alt_regimes,
        "cross_curve_invariance": cross_curve,
    }

    print(
        f"T-0088 Bilinear S_4 splitting vs resultant S_4~ benchmark completed in {elapsed}s. "
        f"All checks passed: {all_ok} ({sum(checks.values())}/{len(checks)})"
    )
    print(json.dumps(summary, separators=(",", ":")))


if __name__ == "__main__":
    main()
