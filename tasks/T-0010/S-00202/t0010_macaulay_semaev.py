#!/usr/bin/env python3
"""
T-0010: Exact Macaulay / XL / Hilbert-Series Benchmark and Algebraic Barrier
Analysis for Symmetric Semaev S_3 and S_4 Polynomial Systems over Prime Fields F_p.

Pure Python 3 standard library implementation (deterministic, zero external deps).
Verifies:
  1. Universal symbolic identities over Z[a, b, xQ][e1, e2, e3]:
       - S_4~(e1,e2,e3; xQ) has 35 monomials, unweighted deg 4, weighted deg 12
       - Unweighted top form on {e1=0}: S_4~^(4)(0, e2, e3; xQ) = (e3 - xQ*e2)^4
         (e3^4 coefficient is identically 1 for ALL p, a, b, xQ including xQ = 0)
       - Weighted top forms: S_3~^[4] = e2^2, S_4~^[12] = e3^4 identically.
  2. Multi-curve prime-order vanishing/non-vanishing & compression audit across
     5 prime-order curves: rand_p1009, rand_p1009_xQ0 (with xQ=0), I-001 (24-bit),
     I-003 (40-bit), I-004 (48-bit).
  3. Distinct-coordinate divisibility equivalence and explicit repeated-coordinate
     counterexample over F_5.
  4. Unweighted projective-infinity defect theorem:
       - Top-form ideal in P^2 has exact Hilbert tail H_top(d) = 4*(B-3) for d >= B-1
         (verified for B=4..8 on both xQ != 0 and xQ = 0).
       - Unweighted affine Macaulay matrix in P^3 recovers the affine root (e1,e2,e3)
         at D_unwt = 2B-2 for B=4,5,6 (cols 84, 165, 286), while its total affine Hilbert
         deficiency H_aff remains permanently trapped at 1 + 4*C(B-2, 2) (floors 5, 13, 25).
  5. Exact weighted homogeneous Hilbert series under wt(e_k) = k:
       - Remainder ideal (R_{m-1},...,R_0) has exact Gaussian binomial HS = [B choose m]_t.
       - S_3~^[4] = e2^2 is exact weighted semi-regular for all B=3..11 (d_reg = B).
       - S_4~^[12] = e3^4 matches Froberg semi-regularity ONLY for B=4..8, and
         STRICTLY VIOLATES weighted semi-regularity for all B=9..14 (d_reg = 2B-2 > d_reg^SR),
         obeying the proved lower bound H(d) >= [t^d][B-1 choose 2]_t (d_reg >= 2B-5),
         while matched generic weighted-degree-12 forms match Froberg on all B=4..14.
  6. Exact affine Macaulay/XL RREF root recovery & refutation benchmarks:
       - S_3 raw vs unweighted S_3~ vs weighted S_3~ across B=3..8
         (weighted S_3~ solves at exact D = 2B-1 with B(B+1) cols).
       - Weighted S_4~ across B=4..7 (unique root s=1) on rand_p1009 and B=4..6 on
         I-001 (24-bit) & I-003 (40-bit), verifying exact D_solv = 3B+2 (cols 147, 237,
         358, 514), 100% root recovery from RREF, and exact refutation (s=0) at D = 3B+3.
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
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_mul(k, P, a, p):
    if k < 0:
        P = ec_neg(P, p)
        k = -k
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def ec_on_curve(P, a, b, p):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def count_curve_points(a, b, p):
    cnt = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            cnt += 2
    return cnt


def find_point_on_curve(a, b, p, x_start=1):
    for x in range(x_start, p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            return (x, 0)
        if pow(rhs, (p - 1) // 2, p) == 1:
            for y in range(1, p):
                if (y * y) % p == rhs:
                    return (x, y)
    raise RuntimeError("No point found")


# ---------------------------------------------------------------------------
# Exact multivariate polynomial arithmetic (over Z if p is None, else over F_p)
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
    R = {}
    for k1, v1 in A.items():
        for k2, v2 in B.items():
            k = tuple(u + w for u, w in zip(k1, k2))
            R[k] = R.get(k, 0) + v1 * v2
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
# Part 1: Universal symbolic identities over Z[a, b, xQ][e1, e2, e3]
# ---------------------------------------------------------------------------

def part1_universal_symbolic_identities():
    # Variables: (x1, x2, x3, xQ, a, b)
    def var(i):
        t = [0] * 6
        t[i] = 1
        return {tuple(t): 1}

    def const(c):
        return {(0,) * 6: c} if c else {}

    x1, x2, x3, xQ, A, B = [var(i) for i in range(6)]

    def s3_coeffs_X(u, v):
        umv = psub(u, v)
        upv = padd(u, v)
        uv = pmul(u, v)
        c2 = pmul(umv, umv)
        c1 = pscale(padd(pmul(upv, padd(uv, A)), pscale(B, 2)), -2)
        c0 = psub(pmul(psub(uv, A), psub(uv, A)), pscale(pmul(B, upv), 4))
        return c2, c1, c0

    c2, c1, c0 = s3_coeffs_X(x1, x2)
    d2, d1, d0 = s3_coeffs_X(x3, xQ)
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
        assert i >= j >= k, f"Non-symmetric leading monomial {best_xyz}"
        p1, p2, p3 = i - j, j - k, k
        coeff_poly = {(0, 0, 0, m[3], m[4], m[5]): v for m, v in rem.items() if m[:3] == best_xyz}
        for m, v in coeff_poly.items():
            S4_sym[(p1, p2, p3)][m[3:]] += v
        term = pmul(coeff_poly, pmul(ppow(E1, p1, 6), pmul(ppow(E2, p2, 6), ppow(E3, p3, 6))))
        rem = psub(rem, term)

    assert len(rem) == 0, "Nonzero remainder in Newton-Waring compression!"
    S4_sym = {k: {mk: mv for mk, mv in v.items() if mv} for k, v in S4_sym.items()}
    S4_sym = {k: v for k, v in S4_sym.items() if v}

    # Check unweighted top form restricted to e1 = 0: must equal (e3 - xQ*e2)^4
    expected_e1_zero = {
        (0, 0, 4): {(0, 0, 0): 1},
        (0, 1, 3): {(1, 0, 0): -4},
        (0, 2, 2): {(2, 0, 0): 6},
        (0, 3, 1): {(3, 0, 0): -4},
        (0, 4, 0): {(4, 0, 0): 1},
    }
    actual_e1_zero = {k: v for k, v in S4_sym.items() if sum(k) == 4 and k[0] == 0}
    top4_e1_zero_exact = (actual_e1_zero == expected_e1_zero)

    # Check weighted top form (wdeg 12): must be identically e3^4
    actual_wdeg12 = {k: v for k, v in S4_sym.items() if k[0] + 2 * k[1] + 3 * k[2] == 12}
    wdeg12_is_e3_4 = (actual_wdeg12 == {(0, 0, 4): {(0, 0, 0): 1}})

    # Also verify S_3~(e1, e2; xQ) over Z[a, b, xQ]
    # S_3(x1, x2, xQ) = (e1^2 - 4 e2) xQ^2 - 2(e1 e2 + a e1 + 2b) xQ + (e2^2 - 2 a e2 + a^2) - 4 b e1
    # Weighted top form is identically e2^2 (wdeg 4)
    s3_raw_poly = padd(padd(pmul(c2, pmul(xQ, xQ)), pmul(c1, xQ)), c0)
    E1_2 = padd(x1, x2)
    E2_2 = pmul(x1, x2)
    rem3 = dict(s3_raw_poly)
    S3_sym = defaultdict(lambda: defaultdict(int))
    while rem3:
        best_xy = max(k[:2] for k in rem3)
        i, j = best_xy
        assert i >= j
        p1, p2 = i - j, j
        coeff_poly = {(0, 0, 0, m[3], m[4], m[5]): v for m, v in rem3.items() if m[:2] == best_xy}
        for m, v in coeff_poly.items():
            S3_sym[(p1, p2)][m[3:]] += v
        term = pmul(coeff_poly, pmul(ppow(E1_2, p1, 6), ppow(E2_2, p2, 6)))
        rem3 = psub(rem3, term)
    assert len(rem3) == 0
    S3_sym = {k: {mk: mv for mk, mv in v.items() if mv} for k, v in S3_sym.items()}
    S3_sym = {k: v for k, v in S3_sym.items() if v}
    wdeg4_is_e2_2 = ({k: v for k, v in S3_sym.items() if k[0] + 2 * k[1] == 4} == {(0, 2): {(0, 0, 0): 1}})
    s3_top2_e1_zero = ({k: v for k, v in S3_sym.items() if sum(k) == 2 and k[0] == 0} == {(0, 2): {(0, 0, 0): 1}})

    return {
        "S3_sym_monomials": len(S3_sym),
        "S3_sym_unwt_deg": max(sum(k) for k in S3_sym),
        "S3_sym_wt_deg": max(k[0] + 2 * k[1] for k in S3_sym),
        "S3_wdeg4_is_e2_sq": wdeg4_is_e2_2,
        "S3_top2_e1_zero_is_e2_sq": s3_top2_e1_zero,
        "S4_sym_monomials": len(S4_sym),
        "S4_sym_unwt_deg": max(sum(k) for k in S4_sym),
        "S4_sym_wt_deg": max(k[0] + 2 * k[1] + 3 * k[2] for k in S4_sym),
        "S4_top4_e1_zero_is_e3_minus_xQ_e2_pow4": top4_e1_zero_exact,
        "S4_wdeg12_is_e3_pow4": wdeg12_is_e3_4,
    }, S3_sym, S4_sym


def specialize_sym_poly(sym_Z, xQ, a, b, p):
    """Evaluate symbolic Z[a, b, xQ][e...] polynomial at (xQ, a, b) mod p."""
    out = {}
    for emon, cdict in sym_Z.items():
        val = 0
        for (qx, qa, qb), c in cdict.items():
            term = c % p
            if qx:
                term = (term * pow(xQ, qx, p)) % p
            if qa:
                term = (term * pow(a, qa, p)) % p
            if qb:
                term = (term * pow(b, qb, p)) % p
            val = (val + term) % p
        if val:
            out[emon] = val
    return out


def build_s3_raw_mod_p(xQ, a, b, p):
    def var(i):
        t = [0, 0]
        t[i] = 1
        return {tuple(t): 1}

    def const(c):
        return {(0, 0): c % p} if c % p else {}

    x1, x2 = var(0), var(1)
    umv = psub(x1, x2, p)
    upv = padd(x1, x2, p)
    uv = pmul(x1, x2, p)
    c2 = pmul(umv, umv, p)
    c1 = pscale(padd(pmul(upv, padd(uv, const(a), p), p), const(2 * b), p), -2, p)
    c0 = psub(pmul(psub(uv, const(a), p), psub(uv, const(a), p), p), pscale(upv, 4 * b, p), p)
    return padd(padd(pscale(c2, xQ * xQ, p), pscale(c1, xQ, p), p), c0, p)


def build_s4_raw_mod_p(xQ, a, b, p):
    def var(i):
        t = [0, 0, 0]
        t[i] = 1
        return {tuple(t): 1}

    def const(c):
        return {(0, 0, 0): c % p} if c % p else {}

    x1, x2, x3 = var(0), var(1), var(2)

    def s3_X(u, v):
        umv = psub(u, v, p)
        upv = padd(u, v, p)
        uv = pmul(u, v, p)
        c2 = pmul(umv, umv, p)
        c1 = pscale(padd(pmul(upv, padd(uv, const(a), p), p), const(2 * b), p), -2, p)
        c0 = psub(pmul(psub(uv, const(a), p), psub(uv, const(a), p), p), pscale(upv, 4 * b, p), p)
        return c2, c1, c0

    c2, c1, c0 = s3_X(x1, x2)
    d2, d1, d0 = s3_X(x3, const(xQ))
    t1 = psub(pmul(c2, d0, p), pmul(c0, d2, p), p)
    t2 = psub(pmul(c2, d1, p), pmul(c1, d2, p), p)
    t3 = psub(pmul(c1, d0, p), pmul(c0, d1, p), p)
    return psub(pmul(t1, t1, p), pmul(t2, t3, p), p)


# ---------------------------------------------------------------------------
# Remainder polynomials & linear algebra over F_p
# ---------------------------------------------------------------------------

def build_rem_affine(F_xs, m, p):
    """Exact remainder polynomials [r_0, ..., r_{m-1}] of g_F(X) mod (X^m - e_1 X^{m-1} + ...)."""
    g = [1]
    for alpha in F_xs:
        ng = [0] * (len(g) + 1)
        for i, c in enumerate(g):
            ng[i + 1] = (ng[i + 1] + c) % p
            ng[i] = (ng[i] - c * alpha) % p
        g = ng
    state = [{} for _ in range(m)]
    state[0] = {(0,) * m: 1}
    res = [{} for _ in range(m)]
    for k, gk in enumerate(g):
        if gk:
            for j in range(m):
                res[j] = padd(res[j], pscale(state[j], gk, p), p)
        if k < len(g) - 1:
            top = state[m - 1]
            new_state = [{} for _ in range(m)]
            for j in range(1, m):
                new_state[j] = dict(state[j - 1])
            for idx in range(m):
                sign = 1 if (idx % 2 == 0) else (p - 1)
                shift = [0] * m
                shift[idx] = 1
                j = m - 1 - idx
                shifted = {}
                for mon, v in top.items():
                    nm = tuple(u + w for u, w in zip(mon, shift))
                    shifted[nm] = (v * sign) % p
                new_state[j] = padd(new_state[j], shifted, p)
            state = new_state
    return res  # [r_0, ..., r_{m-1}]


def build_rem_weighted_top(B, m, p):
    """Exact weighted leading forms [R_0^[B], ..., R_{m-1}^[B-m+1]] of X^B mod h(X)."""
    state = [{} for _ in range(m)]
    state[0] = {(0,) * m: 1}
    for _ in range(B):
        top = state[m - 1]
        new_state = [{} for _ in range(m)]
        for j in range(1, m):
            new_state[j] = dict(state[j - 1])
        for idx in range(m):
            sign = 1 if (idx % 2 == 0) else (p - 1)
            shift = [0] * m
            shift[idx] = 1
            j = m - 1 - idx
            shifted = {}
            for mon, v in top.items():
                nm = tuple(u + w for u, w in zip(mon, shift))
                shifted[nm] = (v * sign) % p
            new_state[j] = padd(new_state[j], shifted, p)
        state = new_state
    return state


def mons_of_wdeg(d, weights):
    m = len(weights)
    res = []

    def rec(i, rem, cur):
        if i == m - 1:
            if rem % weights[i] == 0:
                res.append(tuple(cur + [rem // weights[i]]))
            return
        for c in range(rem // weights[i] + 1):
            rec(i + 1, rem - c * weights[i], cur + [c])

    rec(0, d, [])
    return res


def mons_upto_wdeg(D, weights):
    m = len(weights)
    res = []

    def rec(i, rem, cur):
        if i == m:
            res.append(tuple(cur))
            return
        for c in range(rem // weights[i] + 1):
            rec(i + 1, rem - c * weights[i], cur + [c])

    rec(0, D, [])
    res.sort(key=lambda mon: (sum(c * w for c, w in zip(mon, weights)), mon), reverse=True)
    return res


def sparse_rank_mod_p(rows, p):
    piv = {}
    for row in rows:
        r = dict(row)
        while r:
            c = min(r.keys())
            v = r[c]
            if c in piv:
                pr = piv[c]
                for pc, pv in pr.items():
                    nv = (r.get(pc, 0) - v * pv) % p
                    if nv:
                        r[pc] = nv
                    elif pc in r:
                        del r[pc]
            else:
                iv = mod_inv(v, p)
                piv[c] = {pc: (pv * iv) % p for pc, pv in r.items()}
                break
    return len(piv)


def sparse_rref_solve(rows, cols, m, p):
    piv = {}
    for row in rows:
        r = dict(row)
        while r:
            c = min(r.keys())
            v = r[c]
            if c in piv:
                pr = piv[c]
                for pc, pv in pr.items():
                    nv = (r.get(pc, 0) - v * pv) % p
                    if nv:
                        r[pc] = nv
                    elif pc in r:
                        del r[pc]
            else:
                iv = mod_inv(v, p)
                piv[c] = {pc: (pv * iv) % p for pc, pv in r.items()}
                break
    col_idx = {mon: i for i, mon in enumerate(cols)}
    c_one = col_idx[(0,) * m]
    var_cols = [col_idx[tuple(1 if j == i else 0 for j in range(m))] for i in range(m)]
    min_target = min(var_cols)
    reduced = {}
    for c in sorted([c for c in piv if c >= min_target], reverse=True):
        row = dict(piv[c])
        for pc in list(row.keys()):
            if pc != c and pc in reduced:
                factor = row.pop(pc)
                for k, v in reduced[pc].items():
                    if k == pc:
                        continue
                    nv = (row.get(k, 0) - factor * v) % p
                    if nv:
                        row[k] = nv
                    elif k in row:
                        del row[k]
        reduced[c] = row
    sol = {}
    for i, idx in enumerate(var_cols):
        if idx in reduced:
            row = reduced[idx]
            if set(row.keys()) <= {idx, c_one}:
                sol[i] = (-row.get(c_one, 0)) % p
    return len(piv), len(cols) - len(piv), sol


def froberg_weighted_series(weights, degs, cap=60):
    s = [0] * (cap + 1)
    s[0] = 1
    for w in weights:
        for k in range(w, cap + 1):
            s[k] += s[k - w]
    for d in degs:
        ns = list(s)
        for k in range(d, cap + 1):
            ns[k] -= s[k - d]
        s = ns
    out = []
    for idx, val in enumerate(s):
        if val <= 0:
            return out, idx
        out.append(val)
    return out, None


def gaussian_binomial_series(B, m):
    """Exact polynomial [B choose m]_t = prod_{j=0}^{m-1} (1 - t^{B-j}) / prod_{k=1}^m (1 - t^k)."""
    deg = m * (B - m)
    s = [0] * (deg + 1)
    s[0] = 1
    for k in range(1, m + 1):
        for i in range(k, deg + 1):
            s[i] += s[i - k]
    for j in range(m):
        d = B - j
        ns = list(s)
        for i in range(d, deg + 1):
            ns[i] -= s[i - d]
        s = ns
    return s


def compute_homog_hs(gens, weights, p, max_d=40):
    hs = []
    for d in range(max_d + 1):
        cols = mons_of_wdeg(d, weights)
        col_idx = {mon: i for i, mon in enumerate(cols)}
        rows = []
        for gd, gpoly in gens:
            if d < gd:
                continue
            for mult in mons_of_wdeg(d - gd, weights):
                row = {}
                for mon, v in gpoly.items():
                    nm = tuple(u + w for u, w in zip(mon, mult))
                    row[col_idx[nm]] = (row.get(col_idx[nm], 0) + v) % p
                row = {k: v for k, v in row.items() if v}
                if row:
                    rows.append(row)
        h = len(cols) - sparse_rank_mod_p(rows, p)
        if h == 0:
            return hs, d
        hs.append(h)
    return hs, None


def run_affine_macaulay(gens, weights, D, m, p):
    cols = mons_upto_wdeg(D, weights)
    col_idx = {mon: i for i, mon in enumerate(cols)}
    rows = []
    nnz = 0
    for gd, gpoly in gens:
        if D < gd:
            continue
        for mult in mons_upto_wdeg(D - gd, weights):
            row = {}
            for mon, v in gpoly.items():
                nm = tuple(u + w for u, w in zip(mon, mult))
                row[col_idx[nm]] = (row.get(col_idx[nm], 0) + v) % p
            row = {k: v for k, v in row.items() if v}
            if row:
                rows.append(row)
                nnz += len(row)
    rk, h_aff, sol = sparse_rref_solve(rows, cols, m, p)
    return {
        "D": D,
        "rows": len(rows),
        "cols": len(cols),
        "nnz": nnz,
        "rank": rk,
        "H_aff": h_aff,
        "sol": sol,
    }


# ---------------------------------------------------------------------------
# Main benchmark suite
# ---------------------------------------------------------------------------

def main():
    t_start = time.time()
    rng = random.Random(20261208)

    # 1. Universal symbolic identities over Z[a, b, xQ]
    sym_audit, S3_sym_Z, S4_sym_Z = part1_universal_symbolic_identities()

    # 2. Five prime-order curves (including explicit xQ=0 curve and public I-001, I-003, I-004)
    # Find a prime-order curve over F_1009 having a point with xQ = 0 (i.e. b is a square mod 1009)
    xQ0_curve = None
    for b_root in range(1, 50):
        b_try = (b_root * b_root) % 1009
        for a_try in range(1, 50):
            if (4 * a_try ** 3 + 27 * b_try ** 2) % 1009 == 0:
                continue
            r_try = count_curve_points(a_try, b_try, 1009)
            if is_probable_prime(r_try) and r_try != 1009:
                xQ0_curve = {
                    "name": "rand_p1009_xQ0",
                    "p": 1009, "a": a_try, "b": b_try, "r": r_try,
                    "P": (0, b_root), "xQ_test": 0,
                }
                break
        if xQ0_curve:
            break
    assert xQ0_curve is not None

    # Standard random prime-order curve over F_1009
    r_1009 = count_curve_points(1, 14, 1009)
    assert is_probable_prime(r_1009) and r_1009 == 1013
    P_1009 = find_point_on_curve(1, 14, 1009)

    curves = [
        {"name": "rand_p1009", "p": 1009, "a": 1, "b": 14, "r": 1013, "P": P_1009, "xQ_test": None},
        xQ0_curve,
        {
            "name": "I-001",
            "p": 16417519, "a": 10228913, "b": 11336049, "r": 16411033,
            "P": (652033, 2706993), "xQ_test": 5663872,
        },
        {
            "name": "I-003",
            "p": 754188828643, "a": 185973664824, "b": 18222390091, "r": 754189915343,
            "P": (388651009367, 431926850782), "xQ_test": 100638156030,
        },
        {
            "name": "I-004",
            "p": 162565009918319, "a": 51543341338057, "b": 3593586202510, "r": 162565010571311,
            "P": (55781383506107, 38461373721516), "xQ_test": 131339538292699,
        },
    ]

    curve_audits = {}
    all_curves_vanish_ok = True
    for cv in curves:
        p, a, b, r, P = cv["p"], cv["a"], cv["b"], cv["r"], cv["P"]
        assert is_probable_prime(p) and is_probable_prime(r)
        assert ec_on_curve(P, a, b, p) and ec_mul(r, P, a, p) is None

        # Choose target Q: if xQ_test == 0, use Q = (0, yQ); else use Q = [kQ]P
        if cv["xQ_test"] == 0:
            Q_pt = P
            kQ = 1
        else:
            kQ = rng.randrange(10, r - 10)
            Q_pt = ec_mul(kQ, P, a, p)
        xQ = Q_pt[0]

        S3_raw = build_s3_raw_mod_p(xQ, a, b, p)
        S3_sym = specialize_sym_poly(S3_sym_Z, xQ, a, b, p)
        S4_raw = build_s4_raw_mod_p(xQ, a, b, p)
        S4_sym = specialize_sym_poly(S4_sym_Z, xQ, a, b, p)

        # 50 zero-sum & 50 non-zero-sum tuples for S3/S3~ and S4/S4~
        s3_van, s3_nonvan, s3_eq = 0, 0, 0
        s4_van, s4_nonvan, s4_eq = 0, 0, 0
        for _ in range(50):
            # 2-sum: k1 + k2 = kQ (mod r)
            while True:
                k1 = rng.randrange(2, r - 2)
                k2 = (kQ - k1) % r
                if k2 not in (0, k1, (r - k1) % r):
                    break
            P1, P2 = ec_mul(k1, P, a, p), ec_mul(k2, P, a, p)
            e1, e2 = (P1[0] + P2[0]) % p, (P1[0] * P2[0]) % p
            v_raw = peval(S3_raw, (P1[0], P2[0]), p)
            v_sym = peval(S3_sym, (e1, e2), p)
            if v_raw == 0 and v_sym == 0:
                s3_van += 1
            if v_raw == v_sym:
                s3_eq += 1

            # Non-zero-sum for S3
            while True:
                u1, u2 = rng.randrange(2, r - 2), rng.randrange(2, r - 2)
                if (u1 + u2) % r not in (kQ, (r - kQ) % r) and (u1 - u2) % r not in (kQ, (r - kQ) % r):
                    break
            U1, U2 = ec_mul(u1, P, a, p), ec_mul(u2, P, a, p)
            ue1, ue2 = (U1[0] + U2[0]) % p, (U1[0] * U2[0]) % p
            nv_raw = peval(S3_raw, (U1[0], U2[0]), p)
            nv_sym = peval(S3_sym, (ue1, ue2), p)
            if nv_raw != 0 and nv_sym != 0:
                s3_nonvan += 1
            if nv_raw == nv_sym:
                s3_eq += 1

            # 3-sum: k1 + k2 + k3 = kQ (mod r)
            while True:
                k1, k2 = rng.randrange(2, r - 2), rng.randrange(2, r - 2)
                k3 = (kQ - k1 - k2) % r
                if len({k1, k2, k3, (r - k1) % r, (r - k2) % r, (r - k3) % r}) == 6 and k3 != 0:
                    break
            P1, P2, P3 = ec_mul(k1, P, a, p), ec_mul(k2, P, a, p), ec_mul(k3, P, a, p)
            e1 = (P1[0] + P2[0] + P3[0]) % p
            e2 = (P1[0] * P2[0] + P1[0] * P3[0] + P2[0] * P3[0]) % p
            e3 = (P1[0] * P2[0] * P3[0]) % p
            v4_raw = peval(S4_raw, (P1[0], P2[0], P3[0]), p)
            v4_sym = peval(S4_sym, (e1, e2, e3), p)
            if v4_raw == 0 and v4_sym == 0:
                s4_van += 1
            if v4_raw == v4_sym:
                s4_eq += 1

            # Non-zero-sum for S4 (ensure all 8 sign combinations avoid +/- kQ)
            while True:
                u1, u2, u3 = rng.randrange(2, r - 2), rng.randrange(2, r - 2), rng.randrange(2, r - 2)
                bad = False
                for s1 in (-1, 1):
                    for s2 in (-1, 1):
                        for s3 in (-1, 1):
                            if (s1 * u1 + s2 * u2 + s3 * u3) % r == kQ:
                                bad = True
                if not bad:
                    break
            U1, U2, U3 = ec_mul(u1, P, a, p), ec_mul(u2, P, a, p), ec_mul(u3, P, a, p)
            ue1 = (U1[0] + U2[0] + U3[0]) % p
            ue2 = (U1[0] * U2[0] + U1[0] * U3[0] + U2[0] * U3[0]) % p
            ue3 = (U1[0] * U2[0] * U3[0]) % p
            nv4_raw = peval(S4_raw, (U1[0], U2[0], U3[0]), p)
            nv4_sym = peval(S4_sym, (ue1, ue2, ue3), p)
            if nv4_raw != 0 and nv4_sym != 0:
                s4_nonvan += 1
            if nv4_raw == nv4_sym:
                s4_eq += 1

        ok_cv = (s3_van == 50 and s3_nonvan == 50 and s3_eq == 100 and
                 s4_van == 50 and s4_nonvan == 50 and s4_eq == 100 and
                 S4_sym.get((0, 0, 4), 0) == 1)
        all_curves_vanish_ok = all_curves_vanish_ok and ok_cv
        curve_audits[cv["name"]] = {
            "p_bits": p.bit_length(),
            "xQ": xQ,
            "S3_raw_terms": len(S3_raw),
            "S3_sym_terms": len(S3_sym),
            "S4_raw_terms": len(S4_raw),
            "S4_sym_terms": len(S4_sym),
            "S4_e3_4_coeff": S4_sym.get((0, 0, 4), 0),
            "s3_vanish": f"{s3_van}/50",
            "s3_nonvanish": f"{s3_nonvan}/50",
            "s4_vanish": f"{s4_van}/50",
            "s4_nonvanish": f"{s4_nonvan}/50",
            "ok": ok_cv,
        }

    # 3. Distinct-coordinate divisibility equivalence & F_5 repeated-coordinate counterexample
    rems_f5 = build_rem_affine([0, 1, 2], m=3, p=5)
    # g_F(X) = X(X-1)(X-2) = X^3 - 3X^2 + 2X; h(X) = X^2(X-1) = X^3 - X^2 -> rem = -2X^2 + 2X = 3X^2 + 2X mod 5
    f5_rem_vals = [peval(rj, (1, 0, 0), 5) for rj in rems_f5]  # [r0, r1, r2]
    f5_counterexample_ok = (f5_rem_vals == [0, 2, 3])  # 3X^2 + 2X != 0 mod 5

    # On rand_p1009 with B=6: all C(6,3)=20 distinct triples vanish; all 30 repeated pairs fail
    p0, a0, b0, r0, P0 = 1009, 1, 14, 1013, P_1009
    F6 = [ec_mul(k, P0, a0, p0)[0] for k in (3, 11, 29, 47, 73, 101)]
    assert len(set(F6)) == 6
    rems_F6 = build_rem_affine(F6, m=3, p=p0)
    distinct_van = 0
    for i in range(6):
        for j in range(i + 1, 6):
            for k in range(j + 1, 6):
                ee = ((F6[i] + F6[j] + F6[k]) % p0,
                      (F6[i] * F6[j] + F6[i] * F6[k] + F6[j] * F6[k]) % p0,
                      (F6[i] * F6[j] * F6[k]) % p0)
                if all(peval(rj, ee, p0) == 0 for rj in rems_F6):
                    distinct_van += 1
    repeated_fail = 0
    for i in range(6):
        for j in range(6):
            if i == j:
                continue
            ee = ((2 * F6[i] + F6[j]) % p0,
                  (F6[i] * F6[i] + 2 * F6[i] * F6[j]) % p0,
                  (F6[i] * F6[i] * F6[j]) % p0)
            if any(peval(rj, ee, p0) != 0 for rj in rems_F6):
                repeated_fail += 1
    distinct_vs_repeated_ok = (f5_counterexample_ok and distinct_van == 20 and repeated_fail == 30)

    # 4. Unweighted projective-infinity defect audit (Theorem 2)
    # 4a. P^2 top-form ideal H_top(d) = 4*(B-3) for d >= B-1 on BOTH xQ != 0 and xQ = 0!
    unwt_top_audit = {}
    unwt_top_all_exact = True
    for label, cv_item, xQ_val in [
        ("rand_p1009_xQ_nonzero", curves[0], 56),
        ("rand_p1009_xQ_zero", xQ0_curve, 0),
    ]:
        pc, ac, bc = cv_item["p"], cv_item["a"], cv_item["b"]
        S4_c = specialize_sym_poly(S4_sym_Z, xQ_val, ac, bc, pc)
        S4_top4 = {k: v for k, v in S4_c.items() if sum(k) == 4}
        rows_res = {}
        for B in range(4, 9):
            # Unweighted top forms of r2, r1, r0: e1^{B-3} * (e1, -e2, e3)
            r2_top = {(B - 2, 0, 0): 1}
            r1_top = {(B - 3, 1, 0): pc - 1}
            r0_top = {(B - 3, 0, 1): 1}
            gens = [(4, S4_top4), (B - 2, r2_top), (B - 2, r1_top), (B - 2, r0_top)]
            vals = {}
            for d in (B - 1, B, B + 1):
                cols = mons_of_wdeg(d, [1, 1, 1])
                col_idx = {mon: i for i, mon in enumerate(cols)}
                mrows = []
                for gd, gpoly in gens:
                    if d < gd:
                        continue
                    for mult in mons_of_wdeg(d - gd, [1, 1, 1]):
                        row = {}
                        for mon, v in gpoly.items():
                            nm = (mon[0] + mult[0], mon[1] + mult[1], mon[2] + mult[2])
                            row[col_idx[nm]] = (row.get(col_idx[nm], 0) + v) % pc
                        row = {k: v for k, v in row.items() if v}
                        if row:
                            mrows.append(row)
                vals[d] = len(cols) - sparse_rank_mod_p(mrows, pc)
            ok_b = all(v == 4 * (B - 3) for v in vals.values())
            unwt_top_all_exact = unwt_top_all_exact and ok_b
            rows_res[str(B)] = {"expected": 4 * (B - 3), "H_top": vals, "ok": ok_b}
        unwt_top_audit[label] = rows_res

    # 5. Exact weighted homogeneous Hilbert series & semi-regularity breakdown (Theorem 3)
    # 5a. Remainder ideal Gaussian-binomial identity check
    rem_gauss_ok = True
    for B in range(3, 10):
        rems2 = build_rem_weighted_top(B, 2, p0)
        hs2, _ = compute_homog_hs([(B - 1, rems2[1]), (B, rems2[0])], [1, 2], p0, max_d=30)
        if hs2 != gaussian_binomial_series(B, 2):
            rem_gauss_ok = False
    for B in range(4, 13):
        rems3 = build_rem_weighted_top(B, 3, p0)
        hs3, _ = compute_homog_hs([(B - 2, rems3[2]), (B - 1, rems3[1]), (B, rems3[0])], [1, 2, 3], p0, max_d=40)
        if hs3 != gaussian_binomial_series(B, 3):
            rem_gauss_ok = False

    # 5b. S3~^[4] = e2^2 exact weighted semi-regularity across B = 3..11
    s3_homog_wt_ok = True
    s3_homog_table = []
    for B in range(3, 12):
        rems2 = build_rem_weighted_top(B, 2, p0)
        hs, dreg = compute_homog_hs([(4, {(0, 2): 1}), (B - 1, rems2[1]), (B, rems2[0])], [1, 2], p0, max_d=30)
        sr, sr_dreg = froberg_weighted_series([1, 2], [4, B - 1, B], cap=30)
        ok_b = (hs == sr and dreg == B)
        s3_homog_wt_ok = s3_homog_wt_ok and ok_b
        s3_homog_table.append({"B": B, "d_reg_S3": dreg, "d_reg_SR": sr_dreg, "dim": sum(hs), "matches_SR": hs == sr})

    # 5c. S4~^[12] = e3^4 vs Froberg SR vs Generic wdeg-12 across B = 4..14
    s4_homog_table = []
    s4_sr_matches_4_to_8 = True
    s4_sr_violated_9_to_14 = True
    s4_exact_2B_minus_2_from_7 = True
    s4_surjection_lb_ok = True
    generic_wdeg12_all_sr = True
    m12 = mons_of_wdeg(12, [1, 2, 3])
    for B in range(4, 15):
        rems3 = build_rem_weighted_top(B, 3, p0)
        gens_s4 = [(12, {(0, 0, 4): 1}), (B - 2, rems3[2]), (B - 1, rems3[1]), (B, rems3[0])]
        gen12 = {mon: rng.randrange(1, p0) for mon in m12}
        gens_rand = [(12, gen12), (B - 2, rems3[2]), (B - 1, rems3[1]), (B, rems3[0])]

        hs_s4, dreg_s4 = compute_homog_hs(gens_s4, [1, 2, 3], p0, max_d=40)
        hs_rand, dreg_rand = compute_homog_hs(gens_rand, [1, 2, 3], p0, max_d=40)
        sr, sr_dreg = froberg_weighted_series([1, 2, 3], [12, B - 2, B - 1, B], cap=50)
        lb_series = gaussian_binomial_series(B - 1, 2)

        # Verify surjection lower bound H_s4(d) >= [t^d][B-1 choose 2]_t
        for d_idx, lb_val in enumerate(lb_series):
            actual_val = hs_s4[d_idx] if d_idx < len(hs_s4) else 0
            if actual_val < lb_val:
                s4_surjection_lb_ok = False

        if B <= 8:
            s4_sr_matches_4_to_8 = s4_sr_matches_4_to_8 and (hs_s4 == sr)
        else:
            s4_sr_violated_9_to_14 = s4_sr_violated_9_to_14 and (hs_s4 != sr and dreg_s4 > sr_dreg)
        if B >= 7:
            s4_exact_2B_minus_2_from_7 = s4_exact_2B_minus_2_from_7 and (dreg_s4 == 2 * B - 2)
        generic_wdeg12_all_sr = generic_wdeg12_all_sr and (hs_rand == sr)

        s4_homog_table.append({
            "B": B,
            "d_reg_SR": sr_dreg,
            "d_reg_S4": dreg_s4,
            "d_reg_generic12": dreg_rand,
            "dim_SR": sum(sr),
            "dim_S4": sum(hs_s4),
            "S4_eq_SR": hs_s4 == sr,
            "generic12_eq_SR": hs_rand == sr,
        })

    # 6. Exact affine Macaulay/XL RREF root recovery & refutation benchmarks (Theorem 4)
    # 6a. S3 raw vs unweighted S3~ vs weighted S3~ across B = 3..8 on rand_p1009
    while True:
        sc = rng.sample(range(2, r0 // 2), 10)
        pts = [ec_mul(k, P0, a0, p0) for k in sc]
        xs = [pt[0] for pt in pts]
        if len(set(xs)) < 10:
            continue
        Q2 = ec_add(pts[0], pts[1], a0, p0)
        S3_sym_p = specialize_sym_poly(S3_sym_Z, Q2[0], a0, b0, p0)
        sols = 0
        for i in range(10):
            for j in range(i + 1, 10):
                if peval(S3_sym_p, ((xs[i] + xs[j]) % p0, (xs[i] * xs[j]) % p0), p0) == 0:
                    sols += 1
        if sols == 1:
            break
    e1_2t = (xs[0] + xs[1]) % p0
    e2_2t = (xs[0] * xs[1]) % p0
    S3_raw_p = build_s3_raw_mod_p(Q2[0], a0, b0, p0)

    s3_affine_table = []
    s3_all_recovered = True
    for B in range(3, 9):
        F_xs = xs[:B]
        rems2 = build_rem_affine(F_xs, 2, p0)
        # Weighted S3~
        res_wt_prev = run_affine_macaulay([(4, S3_sym_p), (B - 1, rems2[1]), (B, rems2[0])], [1, 2], 2 * B - 2, 2, p0)
        res_wt = run_affine_macaulay([(4, S3_sym_p), (B - 1, rems2[1]), (B, rems2[0])], [1, 2], 2 * B - 1, 2, p0)
        # Unweighted S3~
        res_unwt = run_affine_macaulay([(2, S3_sym_p), (B - 1, rems2[1]), (B - 1, rems2[0])], [1, 1], 2 * B - 3, 2, p0)
        # Raw S3
        g = [1]
        for alpha in F_xs:
            ng = [0] * (len(g) + 1)
            for idx, c in enumerate(g):
                ng[idx + 1] = (ng[idx + 1] + c) % p0
                ng[idx] = (ng[idx] - c * alpha) % p0
            g = ng
        g1 = {(k, 0): c for k, c in enumerate(g) if c}
        g2 = {(0, k): c for k, c in enumerate(g) if c}
        res_raw = run_affine_macaulay([(4, S3_raw_p), (B, g1), (B, g2)], [1, 1], 2 * B + 1, 2, p0)

        wt_ok = (res_wt_prev["H_aff"] == 2 and res_wt["H_aff"] == 1 and
                 res_wt["sol"] == {0: e1_2t, 1: e2_2t} and res_wt["cols"] == B * (B + 1))
        unwt_ok = (res_unwt["H_aff"] == 1 and res_unwt["sol"] == {0: e1_2t, 1: e2_2t})
        raw_ok = (res_raw["H_aff"] == 2)
        s3_all_recovered = s3_all_recovered and wt_ok and unwt_ok and raw_ok
        s3_affine_table.append({
            "B": B,
            "wt_D_solv": 2 * B - 1, "wt_cols": res_wt["cols"], "wt_nnz": res_wt["nnz"], "wt_rank": res_wt["rank"],
            "unwt_D_solv": 2 * B - 3, "unwt_cols": res_unwt["cols"], "unwt_rank": res_unwt["rank"],
            "raw_D_solv": 2 * B + 1, "raw_cols": res_raw["cols"], "raw_H_aff": res_raw["H_aff"],
            "ok": wt_ok and unwt_ok and raw_ok,
        })

    # 6b. S4~ affine benchmarks:
    #   (i) Weighted S4~ B=4..7 on rand_p1009 (unique planted 3-sum) + unweighted affine floor at B=4,5
    #   (ii) Weighted S4~ refutation (s=0) B=4..6 on rand_p1009 verifying D_refute = 3B+3
    #   (iii) Weighted S4~ B=4..6 on public prime-order curves I-001 (24-bit) and I-003 (40-bit)
    def find_unique_3sum(cv_item, max_B):
        pc, ac, bc, rc, Pc = cv_item["p"], cv_item["a"], cv_item["b"], cv_item["r"], cv_item["P"]
        while True:
            sc = rng.sample(range(2, min(rc // 2, 10**9)), max_B)
            pts = [ec_mul(k, Pc, ac, pc) for k in sc]
            xs = [pt[0] for pt in pts]
            if len(set(xs)) < max_B:
                continue
            Q3 = ec_add(ec_add(pts[0], pts[1], ac, pc), pts[2], ac, pc)
            S4_p = specialize_sym_poly(S4_sym_Z, Q3[0], ac, bc, pc)
            sols = 0
            for i in range(max_B):
                for j in range(i + 1, max_B):
                    for k in range(j + 1, max_B):
                        ee = ((xs[i] + xs[j] + xs[k]) % pc,
                              (xs[i] * xs[j] + xs[i] * xs[k] + xs[j] * xs[k]) % pc,
                              (xs[i] * xs[j] * xs[k]) % pc)
                        if peval(S4_p, ee, pc) == 0:
                            sols += 1
            if sols == 1:
                e_true = {
                    0: (xs[0] + xs[1] + xs[2]) % pc,
                    1: (xs[0] * xs[1] + xs[0] * xs[2] + xs[1] * xs[2]) % pc,
                    2: (xs[0] * xs[1] * xs[2]) % pc,
                }
                return xs, Q3[0], S4_p, e_true

    xs_1009, xQ3_1009, S4_1009, e_true_1009 = find_unique_3sum(curves[0], 7)

    # Unweighted affine S4~ at B=4, 5, 6 (unique root s=1):
    # Even though affine root (e1,e2,e3) is recovered at D_unwt = 2B-2, the total affine
    # Hilbert deficiency H_aff stays permanently trapped at 1 + 4*C(B-2, 2) (checked at D and D+1)!
    unwt_affine_stall = {}
    unwt_affine_stall_ok = True
    for B in [4, 5, 6]:
        D_rec = 2 * B - 2
        rems3 = build_rem_affine(xs_1009[:B], 3, p0)
        gens_u = [(4, S4_1009), (B - 2, rems3[2]), (B - 2, rems3[1]), (B - 2, rems3[0])]
        r_prev = run_affine_macaulay(gens_u, [1, 1, 1], D_rec - 1, 3, p0)
        r_rec = run_affine_macaulay(gens_u, [1, 1, 1], D_rec, 3, p0)
        r_next = run_affine_macaulay(gens_u, [1, 1, 1], D_rec + 1, 3, p0)
        exp_floor = 1 + 4 * ((B - 2) * (B - 3) // 2)
        ok_u = (
            r_prev["sol"] != e_true_1009 and
            r_rec["sol"] == e_true_1009 and
            r_rec["H_aff"] == exp_floor and
            r_next["H_aff"] == exp_floor
        )
        unwt_affine_stall_ok = unwt_affine_stall_ok and ok_u
        unwt_affine_stall[str(B)] = {
            "D_unwt_solv": D_rec,
            "cols_at_D_solv": r_rec["cols"],
            "nnz_at_D_solv": r_rec["nnz"],
            "H_aff_at_D_minus_1_D_D_plus_1": [r_prev["H_aff"], r_rec["H_aff"], r_next["H_aff"]],
            "expected_floor_1_plus_4C_B_2_2": exp_floor,
            "recovered_exact_at_D_solv": r_rec["sol"] == e_true_1009,
            "ok": ok_u,
        }

    # Weighted affine S4~ unique root recovery across rand_p1009 (B=4..7), I-001 (B=4..6), I-003 (B=4..6)
    s4_wt_affine_results = {}
    s4_all_recovered = True
    for cv_item, B_list, pre in [
        (curves[0], [4, 5, 6, 7], (xs_1009, xQ3_1009, S4_1009, e_true_1009)),
        (curves[2], [4, 5, 6], None),  # I-001
        (curves[3], [4, 5, 6], None),  # I-003
    ]:
        pc = cv_item["p"]
        if pre is None:
            xs_c, xQ_c, S4_c, e_true_c = find_unique_3sum(cv_item, max(B_list))
        else:
            xs_c, xQ_c, S4_c, e_true_c = pre
        rows_out = []
        for B in B_list:
            rems3 = build_rem_affine(xs_c[:B], 3, pc)
            gens_w = [(12, S4_c), (B - 2, rems3[2]), (B - 1, rems3[1]), (B, rems3[0])]
            r_prev = run_affine_macaulay(gens_w, [1, 2, 3], 3 * B + 1, 3, pc)
            r_solv = run_affine_macaulay(gens_w, [1, 2, 3], 3 * B + 2, 3, pc)
            # Also verify polynomial X^3 - e1 X^2 + e2 X - e3 vanishes on the 3 planted x-coords
            e1s, e2s, e3s = r_solv["sol"].get(0), r_solv["sol"].get(1), r_solv["sol"].get(2)
            roots_ok = (r_solv["sol"] == e_true_c and all(
                (pow(xi, 3, pc) - e1s * pow(xi, 2, pc) + e2s * xi - e3s) % pc == 0
                for xi in xs_c[:3]
            ))
            ok_b = (r_prev["H_aff"] == 2 and r_solv["H_aff"] == 1 and roots_ok)
            s4_all_recovered = s4_all_recovered and ok_b
            rows_out.append({
                "B": B,
                "D_prev": 3 * B + 1, "H_aff_prev": r_prev["H_aff"],
                "D_solv": 3 * B + 2, "rows": r_solv["rows"], "cols": r_solv["cols"],
                "nnz": r_solv["nnz"], "rank": r_solv["rank"], "H_aff": r_solv["H_aff"],
                "recovered_exact": roots_ok, "ok": ok_b,
            })
        s4_wt_affine_results[cv_item["name"]] = rows_out

    # Weighted affine S4~ refutation (s = 0, no solution in F) at B = 4, 5, 6 on rand_p1009
    while True:
        kn = rng.randrange(5, r0 - 5)
        Qn = ec_mul(kn, P0, a0, p0)
        S4_no = specialize_sym_poly(S4_sym_Z, Qn[0], a0, b0, p0)
        sols = 0
        for i in range(6):
            for j in range(i + 1, 6):
                for k in range(j + 1, 6):
                    ee = ((xs_1009[i] + xs_1009[j] + xs_1009[k]) % p0,
                          (xs_1009[i] * xs_1009[j] + xs_1009[i] * xs_1009[k] + xs_1009[j] * xs_1009[k]) % p0,
                          (xs_1009[i] * xs_1009[j] * xs_1009[k]) % p0)
                    if peval(S4_no, ee, p0) == 0:
                        sols += 1
        if sols == 0:
            break
    s4_refute_table = []
    s4_refute_ok = True
    for B in [4, 5, 6]:
        rems3 = build_rem_affine(xs_1009[:B], 3, p0)
        gens_w = [(12, S4_no), (B - 2, rems3[2]), (B - 1, rems3[1]), (B, rems3[0])]
        r_prev = run_affine_macaulay(gens_w, [1, 2, 3], 3 * B + 2, 3, p0)
        r_ref = run_affine_macaulay(gens_w, [1, 2, 3], 3 * B + 3, 3, p0)
        ok_r = (r_prev["H_aff"] == 1 and r_ref["H_aff"] == 0)
        s4_refute_ok = s4_refute_ok and ok_r
        s4_refute_table.append({
            "B": B, "D_prev": 3 * B + 2, "H_aff_prev": r_prev["H_aff"],
            "D_refute": 3 * B + 3, "cols": r_ref["cols"], "rank": r_ref["rank"],
            "H_aff_refute": r_ref["H_aff"], "ok": ok_r,
        })

    checks = {
        "universal_symbolic_identities_ok": (
            sym_audit["S3_sym_monomials"] == 6 and
            sym_audit["S4_sym_monomials"] == 35 and
            sym_audit["S3_wdeg4_is_e2_sq"] and
            sym_audit["S4_top4_e1_zero_is_e3_minus_xQ_e2_pow4"] and
            sym_audit["S4_wdeg12_is_e3_pow4"]
        ),
        "all_5_prime_order_curves_vanish_and_nonvanish_ok": all_curves_vanish_ok,
        "distinct_vs_repeated_coordinate_equivalence_ok": distinct_vs_repeated_ok,
        "unwt_top4_projective_defect_4_B_minus_3_exact_incl_xQ0": unwt_top_all_exact,
        "unwt_affine_macaulay_stall_floor_exact": unwt_affine_stall_ok,
        "rem_ideal_gaussian_binomial_hs_exact": rem_gauss_ok,
        "s3_homog_wt_exact_semiregular_B3_to_11": s3_homog_wt_ok,
        "s4_homog_wt_matches_sr_B4_to_8_and_breaks_B9_to_14": (
            s4_sr_matches_4_to_8 and s4_sr_violated_9_to_14 and
            s4_exact_2B_minus_2_from_7 and s4_surjection_lb_ok and generic_wdeg12_all_sr
        ),
        "s3_affine_all_recovered_exact_2B_minus_1": s3_all_recovered,
        "s4_wt_affine_all_recovered_exact_3B_plus_2": s4_all_recovered,
        "s4_wt_affine_refutation_exact_3B_plus_3": s4_refute_ok,
    }
    all_ok = all(checks.values())
    elapsed = round(time.time() - t_start, 2)

    summary_out = {
        "ok": all_ok,
        "elapsed_s": elapsed,
        "curves_audited": [c["name"] for c in curves],
        "checks": checks,
        "symbolic_identities": sym_audit,
        "curve_audits": curve_audits,
        "f5_repeated_counterexample_rem": f5_rem_vals,
        "unwt_top_projective_defect": unwt_top_audit,
        "unwt_affine_stall": unwt_affine_stall,
        "s3_homog_wt_table": s3_homog_table,
        "s4_homog_wt_table": s4_homog_table,
        "s3_affine_table": s3_affine_table,
        "s4_wt_affine_results": s4_wt_affine_results,
        "s4_refute_table": s4_refute_table,
    }

    print(f"T-0010 Macaulay/XL Semaev benchmark completed in {elapsed}s. All checks passed: {all_ok} ({sum(checks.values())}/{len(checks)})")
    print(json.dumps(summary_out, separators=(",", ":")))


if __name__ == "__main__":
    main()
