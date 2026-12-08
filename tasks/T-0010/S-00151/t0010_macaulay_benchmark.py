#!/usr/bin/env python3
"""
T-0010 Experiment: Exact Macaulay / XL / Hilbert-Series & Degree-of-Regularity Benchmark
for Raw and Elementary-Symmetric Semaev S_3 and S_4 Polynomial Systems over Prime Fields F_p.

Covers random prime-order curves and public prime-order curves I-001 (24-bit), I-003 (40-bit),
and I-004 (48-bit). Explicitly verifies:
  1. Exact resultant construction S_4 = Res_X(S_3(x1,x2,X), S_3(x3,xQ,X)) and exact Newton-Waring
     elementary-symmetric compression (zero remainder).
  2. Distinct-coordinate equivalence h(X) | g_F(X) <=> r_0=...=r_{m-1}=0 (with explicit
     repeated-coordinate counterexample check).
  3. Exact unweighted & naturally weighted (wt(e_k) = k) homogeneous and affine Macaulay RREF
     over F_p, exact Hilbert functions, exact Froberg semi-regular series comparison,
     proper-intersection verification for unweighted S_4~ top form on {e_3 = 0} (x_Q != 0),
     comparison against generic random systems of identical weighted degrees, and 100%
     planted 2-sum and 3-sum root recovery directly from Macaulay RREF.

Self-contained pure Python 3 (stdlib only). Prints compact single-line JSON on final stdout line.
"""

import json
import math
import random
import time
from collections import defaultdict


# =============================================================================
# 1. Exact Multivariate Polynomial Arithmetic over F_p
#    Poly represented as dict {monomial_tuple: coeff mod p}, non-zero entries only.
# =============================================================================

def p_add(A, B, p: int):
    C = dict(A)
    for m, c in B.items():
        v = (C.get(m, 0) + c) % p
        if v:
            C[m] = v
        elif m in C:
            del C[m]
    return C


def p_sub(A, B, p: int):
    C = dict(A)
    for m, c in B.items():
        v = (C.get(m, 0) - c) % p
        if v:
            C[m] = v
        elif m in C:
            del C[m]
    return C


def p_scale(A, s: int, p: int):
    s %= p
    if s == 0:
        return {}
    return {m: (c * s) % p for m, c in A.items() if (c * s) % p != 0}


def p_mul(A, B, p: int):
    C = defaultdict(int)
    for m1, c1 in A.items():
        for m2, c2 in B.items():
            m = tuple(a + b for a, b in zip(m1, m2))
            C[m] = (C[m] + c1 * c2) % p
    return {m: c for m, c in C.items() if c != 0}


def p_eval(A, vals, p: int) -> int:
    total = 0
    for mon, c in A.items():
        term = c
        for x, e in zip(vals, mon):
            if e:
                term = (term * pow(x, e, p)) % p
        total = (total + term) % p
    return total


def p_deg(A, weights=None) -> int:
    if not A:
        return -1
    if weights is None:
        return max(sum(m) for m in A.keys())
    return max(sum(e * w for e, w in zip(m, weights)) for m in A.keys())


def p_top_form(A, weights=None):
    """Return homogeneous top-degree component of A under given grading weights."""
    d = p_deg(A, weights)
    if d < 0:
        return {}
    if weights is None:
        return {m: c for m, c in A.items() if sum(m) == d}
    return {m: c for m, c in A.items() if sum(e * w for e, w in zip(m, weights)) == d}


# =============================================================================
# 2. Exact Semaev S_3, Resultant S_4, and Exact Newton-Waring Compression
# =============================================================================

def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, a: int, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if p % 4 == 3:
        r = pow(n, (p + 1) // 4, p)
        return r if (r * r) % p == n else None
    if pow(n, (p - 1) // 2, p) != 1:
        return None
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
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def build_S3_raw(a: int, b: int, xQ: int, p: int):
    """Exact S_3(x1, x2, xQ) in variables (x1, x2) mod p."""
    # (x1 - x2)^2 * xQ^2 - 2*((x1+x2)*(x1*x2 + a) + 2*b)*xQ + (x1*x2 - a)^2 - 4*b*(x1+x2)
    xQ2 = (xQ * xQ) % p
    raw = {
        (2, 0): xQ2,
        (0, 2): xQ2,
        (1, 1): (-2 * xQ2 - 2 * a) % p,
        (2, 1): (-2 * xQ) % p,
        (1, 2): (-2 * xQ) % p,
        (2, 2): 1,
        (1, 0): (-2 * a * xQ - 4 * b) % p,
        (0, 1): (-2 * a * xQ - 4 * b) % p,
        (0, 0): (a * a - 4 * b * xQ) % p,
    }
    return {m: c for m, c in raw.items() if c != 0}


def build_S4_raw(a: int, b: int, xQ: int, p: int):
    """
    Exact S_4(x1, x2, x3, xQ) = Res_X(S_3(x1, x2, X), S_3(x3, xQ, X)) in (x1, x2, x3) mod p.
    Uses exact quadratic Bezout resultant: (A2*B0 - A0*B2)^2 - (A2*B1 - A1*B2)*(A1*B0 - A0*B1).
    """
    # P(X) = S_3(x1, x2, X) = A2*X^2 + A1*X + A0
    A2 = {(2, 0, 0): 1, (0, 2, 0): 1, (1, 1, 0): (-2) % p}
    A1 = {
        (2, 1, 0): (-2) % p, (1, 2, 0): (-2) % p,
        (1, 0, 0): (-2 * a) % p, (0, 1, 0): (-2 * a) % p,
        (0, 0, 0): (-4 * b) % p,
    }
    A0 = {
        (2, 2, 0): 1, (1, 1, 0): (-2 * a) % p,
        (1, 0, 0): (-4 * b) % p, (0, 1, 0): (-4 * b) % p,
        (0, 0, 0): (a * a) % p,
    }
    # Q(X) = S_3(x3, xQ, X) = B2*X^2 + B1*X + B0
    B2 = {(0, 0, 2): 1, (0, 0, 1): (-2 * xQ) % p, (0, 0, 0): (xQ * xQ) % p}
    B1 = {
        (0, 0, 2): (-2 * xQ) % p,
        (0, 0, 1): (-2 * (xQ * xQ + a)) % p,
        (0, 0, 0): (-2 * (a * xQ + 2 * b)) % p,
    }
    B0 = {
        (0, 0, 2): (xQ * xQ) % p,
        (0, 0, 1): (-2 * a * xQ - 4 * b) % p,
        (0, 0, 0): (a * a - 4 * b * xQ) % p,
    }
    for D in (A2, A1, A0, B2, B1, B0):
        for k in list(D.keys()):
            if D[k] % p == 0:
                del D[k]

    M1 = p_sub(p_mul(A2, B0, p), p_mul(A0, B2, p), p)
    M2 = p_sub(p_mul(A2, B1, p), p_mul(A1, B2, p), p)
    M3 = p_sub(p_mul(A1, B0, p), p_mul(A0, B1, p), p)
    return p_sub(p_mul(M1, M1, p), p_mul(M2, M3, p), p)


def newton_waring_compress(F, n_vars: int, p: int):
    """
    Exact Newton-Waring reduction of a symmetric polynomial F(x_1, ..., x_n) into
    F_sym(e_1, ..., e_n) with ZERO remainder verification!
    Uses lexicographic leading-monomial elimination on e_1^{d_1-d_2} * ... * e_n^{d_n}.
    """
    # Build elementary symmetric polynomials e_1, ..., e_n in x_1..x_n
    # e_k = sum_{i1 < ... < ik} x_{i1}...x_{ik}
    from itertools import combinations
    elem_polys = []
    for k in range(1, n_vars + 1):
        ep = {}
        for comb in combinations(range(n_vars), k):
            mon = [0] * n_vars
            for idx in comb:
                mon[idx] = 1
            ep[tuple(mon)] = 1
        elem_polys.append(ep)

    # Precompute powers cache for speed
    pow_cache = {}
    def get_elem_pow(k_idx: int, exp: int):
        if exp == 0:
            return {(0,) * n_vars: 1}
        key = (k_idx, exp)
        if key not in pow_cache:
            base = elem_polys[k_idx]
            res = {(0,) * n_vars: 1}
            cur = base
            e = exp
            while e > 0:
                if e & 1:
                    res = p_mul(res, cur, p)
                cur = p_mul(cur, cur, p)
                e >>= 1
            pow_cache[key] = res
        return pow_cache[key]

    rem = dict(F)
    F_sym = defaultdict(int)
    while rem:
        # Pick lex-largest monomial (a_1 >= a_2 >= ... >= a_n for symmetric F)
        lm = max(rem.keys())
        # Verify symmetry: lex-largest monomial must have non-increasing exponents
        for i in range(n_vars - 1):
            assert lm[i] >= lm[i + 1], f"Polynomial is not symmetric! lm={lm}"
        lc = rem[lm]
        # Exponents of e_1, ..., e_n: b_k = a_k - a_{k+1} (with a_{n+1} = 0)
        b_exps = tuple(lm[i] - (lm[i + 1] if i + 1 < n_vars else 0) for i in range(n_vars))
        F_sym[b_exps] = (F_sym[b_exps] + lc) % p
        # Build lc * prod e_k^{b_k}
        term = {(0,) * n_vars: lc}
        for k_idx, be in enumerate(b_exps):
            if be > 0:
                term = p_mul(term, get_elem_pow(k_idx, be), p)
        rem = p_sub(rem, term, p)
    return {m: c for m, c in F_sym.items() if c != 0}


# =============================================================================
# 3. Exact Factor-Base Annihilating Remainder System h(X) | g_F(X)
# =============================================================================

def poly_from_roots_1d(roots, p: int):
    """Return monic polynomial g(X) = prod_{r in roots} (X - r) mod p as list [c_0, ..., c_B]."""
    g = [1]
    for r in roots:
        nxt = [0] * (len(g) + 1)
        for i, c in enumerate(g):
            nxt[i + 1] = (nxt[i + 1] + c) % p
            nxt[i] = (nxt[i] - c * r) % p
        g = nxt
    return g


def build_symmetric_fb_remainder_system(fb_xs, m: int, p: int):
    """
    For squarefree g_F(X) = prod_{alpha in fb_xs} (X - alpha) of degree B = len(fb_xs) >= m,
    compute the exact polynomial remainder of g_F(X) modulo
      h(X) = X^m - e_1 X^{m-1} + e_2 X^{m-2} - ... + (-1)^m e_m
    returning the m coefficient polynomials [r_0(e), r_1(e), ..., r_{m-1}(e)] in F_p[e_1,...,e_m].
    Exact equivalence (stated explicitly for pairwise-distinct coordinates):
      x_1, ..., x_m pairwise distinct in fb_xs  <=>  h(X) | g_F(X)  <=>  r_0(e) = ... = r_{m-1}(e) = 0.
    """
    g = poly_from_roots_1d(fb_xs, p)
    B = len(g) - 1
    assert B >= m
    # Represent X^k mod h(X) as list of m polynomials in (e_1, ..., e_m)
    zero_m = (0,) * m
    # X^0..X^{m-1}
    rem_pows = []
    for k in range(m):
        vec = [{} for _ in range(m)]
        vec[k] = {zero_m: 1}
        rem_pows.append(vec)
    # X^m = sum_{j=1}^m (-1)^{j-1} e_j X^{m-j}
    e_mon = []
    for j in range(m):
        mon = [0] * m
        mon[j] = 1
        sgn = 1 if (j % 2 == 0) else (p - 1)
        e_mon.append({tuple(mon): sgn})

    for k in range(m, B + 1):
        prev = rem_pows[-1]
        # Multiply prev by X: shift up by 1, replace top coeff prev[m-1] * X^m
        top = prev[m - 1]
        cur = [{} for _ in range(m)]
        for idx in range(m - 1):
            cur[idx + 1] = dict(prev[idx])
        if top:
            for j in range(m):
                # term (-1)^{j-1} e_j * X^{m - 1 - j}
                target_deg = m - 1 - j
                prod = p_mul(top, e_mon[j], p)
                cur[target_deg] = p_add(cur[target_deg], prod, p)
        rem_pows.append(cur)

    # Combine g(X) = sum_{k=0}^B g[k] * X^k mod h(X)
    R = [{} for _ in range(m)]
    for k, ck in enumerate(g):
        if ck:
            for idx in range(m):
                if rem_pows[k][idx]:
                    R[idx] = p_add(R[idx], p_scale(rem_pows[k][idx], ck, p), p)
    return R


# =============================================================================
# 4. Exact Macaulay / XL Gaussian Elimination, Hilbert Series & Froberg Bound
# =============================================================================

def enumerate_monomials(n_vars: int, max_deg: int, weights=None, exact_deg: bool = False):
    """Enumerate all monomials in n_vars with weighted degree <= max_deg (or == max_deg)."""
    if weights is None:
        weights = (1,) * n_vars
    res = []

    def rec(idx: int, rem: int, cur):
        if idx == n_vars:
            if not exact_deg or rem == 0:
                res.append(tuple(cur))
            return
        w = weights[idx]
        max_e = rem // w
        for e in range(max_e + 1):
            cur.append(e)
            rec(idx + 1, rem - e * w, cur)
            cur.pop()

    rec(0, max_deg, [])
    # Sort descending by (weighted_deg, lex) so RREF eliminates highest degrees first (grevlex/weighted)
    res.sort(key=lambda m: (sum(e * w for e, w in zip(m, weights)), m), reverse=True)
    return res


def sparse_rref_fp(rows, p: int):
    """
    Exact sparse Gaussian elimination over F_p.
    Each row is a dict {col_idx: val mod p} (col_idx 0 = highest-priority monomial).
    Returns (rank, pivots_dict) where pivots_dict[col_idx] is reduced row with leading coeff 1 at col_idx.
    """
    pivots = {}
    for row in rows:
        cur = {c: v % p for c, v in row.items() if v % p != 0}
        while cur:
            lead = min(cur.keys())
            if lead in pivots:
                piv = pivots[lead]
                factor = cur[lead]
                for c, pv in piv.items():
                    nv = (cur.get(c, 0) - factor * pv) % p
                    if nv:
                        cur[c] = nv
                    elif c in cur:
                        del cur[c]
            else:
                inv_lc = pow(cur[lead], -1, p)
                pivots[lead] = {c: (v * inv_lc) % p for c, v in cur.items()}
                break
    return len(pivots), pivots


def full_rref_from_pivots(pivots, p: int):
    """Back-substitute pivots to full RREF so linear polynomials e_i - v_i = 0 are directly readable."""
    cols_desc = sorted(pivots.keys(), reverse=True)
    rref = {c: dict(pivots[c]) for c in cols_desc}
    for col in cols_desc:
        piv = rref[col]
        # Substitute into all rows with lead < col that contain col
        for other_col in cols_desc:
            if other_col >= col:
                continue
            orow = rref[other_col]
            if col in orow:
                factor = orow[col]
                for c, pv in piv.items():
                    nv = (orow.get(c, 0) - factor * pv) % p
                    if nv:
                        orow[c] = nv
                    elif c in orow:
                        del orow[c]
    return rref


def macaulay_degree_sweep(polys, n_vars: int, p: int, weights=None, max_d: int = 20, target_root=None):
    """
    Compute exact homogeneous top-ideal Hilbert function H_hom(d) and affine Macaulay
    Hilbert function H_aff(d) = |Mon(<=d)| - rank(M_d) over F_p for d = 0..max_d.
    Also extracts exact degree of regularity d_reg (first d where H_hom(d) == 0, or None)
    and exact solving degree d_solv (first d where affine RREF recovers linear equations
    e_i = target_root[i] for all i = 1..n_vars!).
    """
    if weights is None:
        weights = (1,) * n_vars
    top_polys = [p_top_form(f, weights) for f in polys]
    f_degs = [p_deg(f, weights) for f in polys]

    # Exact homogeneous Hilbert function H_hom(d) = |Mon(==d)| - rank(M_d^hom)
    h_hom = []
    d_reg = None
    for d in range(max_d + 1):
        cols = enumerate_monomials(n_vars, d, weights, exact_deg=True)
        col_idx = {m: i for i, m in enumerate(cols)}
        rows = []
        for f_top, fd in zip(top_polys, f_degs):
            if fd <= d:
                mults = enumerate_monomials(n_vars, d - fd, weights, exact_deg=True)
                for mult in mults:
                    row = {}
                    for fm, fc in f_top.items():
                        mm = tuple(a + b for a, b in zip(fm, mult))
                        row[col_idx[mm]] = (row.get(col_idx[mm], 0) + fc) % p
                    rows.append(row)
        rk, _ = sparse_rref_fp(rows, p)
        hd = len(cols) - rk
        h_hom.append(hd)
        if d_reg is None and d >= min(f_degs) and hd == 0:
            d_reg = d

    # Exact affine Macaulay solving degree d_solv & root recovery
    h_aff = []
    d_solv = None
    root_recovered = False
    max_cols_at_solv = 0
    for d in range(min(f_degs), max_d + 1):
        cols = enumerate_monomials(n_vars, d, weights, exact_deg=False)
        col_idx = {m: i for i, m in enumerate(cols)}
        rows = []
        for f, fd in zip(polys, f_degs):
            if fd <= d:
                mults = enumerate_monomials(n_vars, d - fd, weights, exact_deg=False)
                for mult in mults:
                    row = {}
                    for fm, fc in f.items():
                        mm = tuple(a + b for a, b in zip(fm, mult))
                        row[col_idx[mm]] = (row.get(col_idx[mm], 0) + fc) % p
                    rows.append(row)
        rk, pivots = sparse_rref_fp(rows, p)
        dim_quot = len(cols) - rk
        h_aff.append((d, len(cols), rk, dim_quot))
        # Check if affine RREF isolates the unique planted root (dim_quot == 1 -> linear forms e_i - v_i = 0)
        if target_root is not None and d_solv is None and dim_quot == 1:
            rref = full_rref_from_pivots(pivots, p)
            const_col = col_idx[(0,) * n_vars]
            rec = []
            ok_lin = True
            for i in range(n_vars):
                u_mon = tuple(1 if j == i else 0 for j in range(n_vars))
                uc = col_idx[u_mon]
                if uc in rref:
                    rrow = rref[uc]
                    if set(rrow.keys()).issubset({uc, const_col}):
                        val = (-rrow.get(const_col, 0)) % p
                        rec.append(val)
                    else:
                        ok_lin = False
                        break
                else:
                    ok_lin = False
                    break
            if ok_lin and tuple(rec) == tuple(target_root):
                d_solv = d
                root_recovered = True
                max_cols_at_solv = len(cols)
                break

    return {
        "poly_degrees": f_degs,
        "h_hom": h_hom,
        "d_reg": d_reg,
        "d_solv": d_solv,
        "root_recovered": root_recovered,
        "cols_at_d_solv": max_cols_at_solv,
        "final_aff_dim": h_aff[-1][3] if h_aff else None,
    }


def froberg_semiregular_series(weights, poly_degs, max_d: int):
    """
    Compute the exact Froberg / Bardet-Faugere-Salvy semi-regular Hilbert series:
      HS_sr(t) = [ prod_{i} (1 - t^{d_i}) / prod_{j} (1 - t^{w_j}) ]_+
    truncated at the first non-positive coefficient (giving theoretical d_reg^sr).
    """
    # Start with [1, 0, ..., 0] of length max_d + 1
    num = [0] * (max_d + 1)
    num[0] = 1
    # Multiply by (1 - t^{d_i})
    for d in poly_degs:
        for k in range(max_d, d - 1, -1):
            num[k] -= num[k - d]
    # Divide by (1 - t^{w_j})
    for w in weights:
        for k in range(w, max_d + 1):
            num[k] += num[k - w]
    # Truncate at first non-positive term
    hs = []
    d_reg_sr = None
    for d, val in enumerate(num):
        if val <= 0:
            if d_reg_sr is None:
                d_reg_sr = d
            hs.append(0)
        else:
            hs.append(val if d_reg_sr is None else 0)
    return hs, d_reg_sr


def random_generic_system(n_vars: int, poly_degs, weights, p: int, rng: random.Random):
    """Generate a generic dense random homogeneous system of exact weighted degrees poly_degs over F_p."""
    polys = []
    for d in poly_degs:
        mons = enumerate_monomials(n_vars, d, weights, exact_deg=True)
        polys.append({m: rng.randrange(1, p) for m in mons})
    return polys


# =============================================================================
# 5. Main Benchmark Suite
# =============================================================================

def main():
    t0 = time.time()
    rng = random.Random(20261210)

    # Test curves: 1 small prime-order curve + 3 actual public prime-order curves (I-001 24b, I-003 40b, I-004 48b)
    test_curves = [
        {"id": "rand_p1009", "p": 1009, "a": 17, "b": 29, "r": 977, "P": None},
        {"id": "I-001", "p": 16417519, "a": 10228913, "b": 11336049, "r": 16411033, "P": (652033, 2706993)},
        {"id": "I-003", "p": 754188828643, "a": 185973664824, "b": 18222390091, "r": 754189915343, "P": (388651009367, 431926850782)},
        {"id": "I-004", "p": 162565009918319, "a": 51543341338057, "b": 3593586202510, "r": 162565010571311, "P": (55781383506107, 38461373721516)},
    ]
    # Find a verified prime-order curve over p = 1009
    p_sm = 1009
    for b_try in range(1, 200):
        cnt = 1
        for x in range(p_sm):
            rhs = (x * x * x + 17 * x + b_try) % p_sm
            if rhs == 0:
                cnt += 1
            elif pow(rhs, (p_sm - 1) // 2, p_sm) == 1:
                cnt += 2
        if cnt != p_sm and all(cnt % d != 0 for d in range(2, math.isqrt(cnt) + 1)):
            for x in range(p_sm):
                y = tonelli_shanks((x * x * x + 17 * x + b_try) % p_sm, p_sm)
                if y is not None and y != 0:
                    if ec_mul(cnt, (x, y), 17, p_sm) is None:
                        test_curves[0] = {"id": "rand_p1009", "p": p_sm, "a": 17, "b": b_try, "r": cnt, "P": (x, y)}
                        break
            break
    assert test_curves[0]["P"] is not None

    # -------------------------------------------------------------------------
    # Part 1: Exact Newton-Waring Compression & S_3 / S_4 Vanishing + Properness Audit
    # -------------------------------------------------------------------------
    compression_audit = {}
    all_vanish_ok = True
    all_proper_e2_4_ok = True

    for c in test_curves:
        p, a, b, r, P0 = c["p"], c["a"], c["b"], c["r"], c["P"]
        # Pick 3 distinct random points P1, P2, P3 and target Q2 = P1 + P2, Q3 = P1 + P2 + P3
        ks = rng.sample(range(5, min(r - 5, 50000)), 4)
        P1 = ec_mul(ks[0], P0, a, p)
        P2 = ec_mul(ks[1], P0, a, p)
        P3 = ec_mul(ks[2], P0, a, p)
        Q2 = ec_add(P1, P2, a, p)
        Q3 = ec_add(Q2, P3, a, p)
        P_bad = ec_mul(ks[3], P0, a, p)

        S3_raw = build_S3_raw(a, b, Q2[0], p)
        S3_sym = newton_waring_compress(S3_raw, 2, p)

        S4_raw = build_S4_raw(a, b, Q3[0], p)
        S4_sym = newton_waring_compress(S4_raw, 3, p)

        # Verify exact vanishing on planted zero-sum tuples & non-vanishing on random tuple
        e1_2 = (P1[0] + P2[0]) % p
        e2_2 = (P1[0] * P2[0]) % p
        e1_3 = (P1[0] + P2[0] + P3[0]) % p
        e2_3 = (P1[0] * P2[0] + P1[0] * P3[0] + P2[0] * P3[0]) % p
        e3_3 = (P1[0] * P2[0] * P3[0]) % p

        v3_raw = p_eval(S3_raw, (P1[0], P2[0]), p)
        v3_sym = p_eval(S3_sym, (e1_2, e2_2), p)
        v3_bad = p_eval(S3_raw, (P1[0], P_bad[0]), p)
        v4_raw = p_eval(S4_raw, (P1[0], P2[0], P3[0]), p)
        v4_sym = p_eval(S4_sym, (e1_3, e2_3, e3_3), p)
        v4_bad = p_eval(S4_raw, (P1[0], P2[0], P_bad[0]), p)

        if not (v3_raw == 0 and v3_sym == 0 and v4_raw == 0 and v4_sym == 0 and v3_bad != 0 and v4_bad != 0):
            all_vanish_ok = False

        # Verify exact proper-intersection certificate on unweighted degree-4 top form of S_4~:
        # The factor-base remainder top ideal is e_1^{B-3} * <e_1, e_2, e_3> (thickened hyperplane {e_1 = 0}).
        # On {e_1 = 0}, the e_3^4 coefficient of S_4~^(4)(0, e_2, e_3; x_Q) is IDENTICALLY 1 (mod p),
        # proving e_1 NEVER divides S_4~^(4) for any curve (a, b, p) or target x_Q!
        top4 = p_top_form(S4_sym, weights=(1, 1, 1))
        c_e3_4 = top4.get((0, 0, 4), 0)
        c_e2_4 = top4.get((0, 4, 0), 0)
        exp_e2_4 = pow(Q3[0], 4, p)
        proper_ok = (c_e3_4 == 1 and c_e2_4 == exp_e2_4)
        if not proper_ok:
            all_proper_e2_4_ok = False

        compression_audit[c["id"]] = {
            "S3_raw_deg": p_deg(S3_raw),
            "S3_raw_terms": len(S3_raw),
            "S3_sym_unwt_deg": p_deg(S3_sym),
            "S3_sym_wt_deg": p_deg(S3_sym, (1, 2)),
            "S3_sym_terms": len(S3_sym),
            "S4_raw_deg": p_deg(S4_raw),
            "S4_raw_terms": len(S4_raw),
            "S4_sym_unwt_deg": p_deg(S4_sym),
            "S4_sym_wt_deg": p_deg(S4_sym, (1, 2, 3)),
            "S4_sym_terms": len(S4_sym),
            "top4_e3_4_eq_1_proper_on_e1_eq_0": proper_ok,
        }

    # Explicit counterexample check for repeated coordinates (verifying distinct-coordinate hypothesis!)
    # Over F_5, F = {0, 1, 2}, g(X) = X(X-1)(X-2), repeated coords (0, 0, 1) => e = (1, 0, 0):
    R_rep = build_symmetric_fb_remainder_system([0, 1, 2], 3, 5)
    rep_vals = [p_eval(ri, (1, 0, 0), 5) for ri in R_rep]
    dist_vals = [p_eval(ri, (3, 2, 0), 5) for ri in R_rep]  # distinct (0, 1, 2) => e1=3, e2=2, e3=0
    distinct_hypothesis_check_ok = (any(v != 0 for v in rep_vals) and all(v == 0 for v in dist_vals))

    # -------------------------------------------------------------------------
    # Part 2: Exact Macaulay / XL Degree-of-Regularity & Hilbert Series Benchmarks
    #         Performed directly on 24-bit public prime-order curve I-001!
    # -------------------------------------------------------------------------
    c_bm = test_curves[1]  # I-001 (24-bit prime order!)
    p, a, b, r, P0 = c_bm["p"], c_bm["a"], c_bm["b"], c_bm["r"], c_bm["P"]

    # Pick 8 distinct random curve points for factor bases of sizes B = 3..7
    pts_pool = []
    seen_x = set()
    for step in range(10, 100):
        Pt = ec_mul(step * 137 + 11, P0, a, p)
        if Pt is not None and Pt[0] not in seen_x:
            seen_x.add(Pt[0])
            pts_pool.append(Pt)
            if len(pts_pool) == 8:
                break

    # 2A. Raw S_3 vs Symmetric S_3~ (unweighted & weighted wt=(1,2)) for B in {3, 4, 5, 6}
    Q2 = ec_add(pts_pool[0], pts_pool[1], a, p)
    e_target2 = ((pts_pool[0][0] + pts_pool[1][0]) % p, (pts_pool[0][0] * pts_pool[1][0]) % p)
    S3_raw = build_S3_raw(a, b, Q2[0], p)
    S3_sym = newton_waring_compress(S3_raw, 2, p)

    s3_benchmarks = {}
    s3_all_recovered = True
    s3_all_match_froberg = True

    for B in (3, 4, 5, 6):
        fb_xs = [pt[0] for pt in pts_pool[:B]]
        # Raw system: {S3_raw(x1, x2), g_F(x1), g_F(x2)}
        g_list = poly_from_roots_1d(fb_xs, p)
        g_x1 = {(i, 0): c for i, c in enumerate(g_list) if c}
        g_x2 = {(0, i): c for i, c in enumerate(g_list) if c}
        raw_res = macaulay_degree_sweep([S3_raw, g_x1, g_x2], 2, p, weights=(1, 1), max_d=2 * B + 3, target_root=None)
        _, raw_sr_dreg = froberg_semiregular_series((1, 1), raw_res["poly_degrees"], 2 * B + 3)

        # Symmetric system: {S3_sym(e1, e2), r_0(e1, e2), r_1(e1, e2)}
        R2 = build_symmetric_fb_remainder_system(fb_xs, 2, p)
        sym_polys = [S3_sym] + R2

        # Unweighted symmetric
        sym_unwt = macaulay_degree_sweep(sym_polys, 2, p, weights=(1, 1), max_d=2 * B + 2, target_root=e_target2)
        hs_sr_unwt, dreg_sr_unwt = froberg_semiregular_series((1, 1), sym_unwt["poly_degrees"], 2 * B + 2)

        # Naturally weighted symmetric wt = (1, 2)
        sym_wt = macaulay_degree_sweep(sym_polys, 2, p, weights=(1, 2), max_d=2 * B + 4, target_root=e_target2)
        hs_sr_wt, dreg_sr_wt = froberg_semiregular_series((1, 2), sym_wt["poly_degrees"], 2 * B + 4)

        # Matched generic random system of identical weighted degrees
        gen_polys_wt = random_generic_system(2, sym_wt["poly_degrees"], (1, 2), p, rng)
        gen_wt = macaulay_degree_sweep(gen_polys_wt, 2, p, weights=(1, 2), max_d=2 * B + 4, target_root=None)

        if not sym_wt["root_recovered"]:
            s3_all_recovered = False
        if sym_wt["d_reg"] != dreg_sr_wt or sym_wt["h_hom"] != hs_sr_wt:
            s3_all_match_froberg = False

        s3_benchmarks[f"B{B}"] = {
            "raw_S3_degs": raw_res["poly_degrees"],
            "raw_S3_d_reg": raw_res["d_reg"],
            "raw_S3_froberg_d_reg": raw_sr_dreg,
            "sym_unwt_degs": sym_unwt["poly_degrees"],
            "sym_unwt_d_reg": sym_unwt["d_reg"],
            "sym_unwt_froberg_d_reg": dreg_sr_unwt,
            "sym_unwt_d_solv": sym_unwt["d_solv"],
            "sym_wt_degs": sym_wt["poly_degrees"],
            "sym_wt_d_reg": sym_wt["d_reg"],
            "sym_wt_froberg_d_reg": dreg_sr_wt,
            "sym_wt_generic_d_reg": gen_wt["d_reg"],
            "sym_wt_d_solv": sym_wt["d_solv"],
            "sym_wt_cols_at_solv": sym_wt["cols_at_d_solv"],
            "sym_wt_root_recovered": sym_wt["root_recovered"],
            "sym_wt_hs_exact_match_froberg": sym_wt["h_hom"] == hs_sr_wt,
        }

    # 2B. Symmetric S_4~ (unweighted vs naturally weighted wt=(1,2,3)) for B in {4, 5, 6}
    Q3 = ec_add(ec_add(pts_pool[0], pts_pool[1], a, p), pts_pool[2], a, p)
    x1, x2, x3 = pts_pool[0][0], pts_pool[1][0], pts_pool[2][0]
    e_target3 = ((x1 + x2 + x3) % p, (x1 * x2 + x1 * x3 + x2 * x3) % p, (x1 * x2 * x3) % p)
    S4_raw = build_S4_raw(a, b, Q3[0], p)
    S4_sym = newton_waring_compress(S4_raw, 3, p)

    s4_benchmarks = {}
    s4_all_wt_recovered = True
    s4_all_wt_match_froberg = True
    s4_unwt_defect_matches_4_B_minus_3 = True

    for B in (4, 5, 6):
        fb_xs = [pt[0] for pt in pts_pool[:B]]
        R3 = build_symmetric_fb_remainder_system(fb_xs, 3, p)
        # Verify exact unweighted top forms: r_0^top = e1^{B-3}*e3, r_1^top = -e1^{B-3}*e2, r_2^top = e1^{B-2}
        assert p_top_form(R3[0], (1, 1, 1)) == {(B - 3, 0, 1): 1}
        assert p_top_form(R3[1], (1, 1, 1)) == {(B - 3, 1, 0): p - 1}
        assert p_top_form(R3[2], (1, 1, 1)) == {(B - 2, 0, 0): 1}
        sym_polys = [S4_sym] + R3

        # Unweighted sweep up to d = B + 5 (showing exact constant Hilbert tail 4*(B - 3)!)
        max_d_unwt = B + 5
        unwt = macaulay_degree_sweep(sym_polys, 3, p, weights=(1, 1, 1), max_d=max_d_unwt, target_root=None)
        hs_sr_unwt, dreg_sr_unwt = froberg_semiregular_series((1, 1, 1), unwt["poly_degrees"], max_d_unwt)
        tail_val = unwt["h_hom"][-1]
        if tail_val != 4 * (B - 3) or unwt["d_reg"] is not None:
            s4_unwt_defect_matches_4_B_minus_3 = False

        # Naturally weighted wt = (1, 2, 3): max_d = 3*B + 3 (covers both d_reg and d_solv!)
        max_d_wt = 3 * B + 3
        wt = macaulay_degree_sweep(sym_polys, 3, p, weights=(1, 2, 3), max_d=max_d_wt, target_root=e_target3)
        hs_sr_wt, dreg_sr_wt = froberg_semiregular_series((1, 2, 3), wt["poly_degrees"], max_d_wt)

        # Matched generic random weighted system
        gen_polys_wt = random_generic_system(3, wt["poly_degrees"], (1, 2, 3), p, rng)
        gen_wt = macaulay_degree_sweep(gen_polys_wt, 3, p, weights=(1, 2, 3), max_d=max_d_wt, target_root=None)

        if not wt["root_recovered"]:
            s4_all_wt_recovered = False
        if wt["d_reg"] != dreg_sr_wt or wt["h_hom"] != hs_sr_wt:
            s4_all_wt_match_froberg = False

        s4_benchmarks[f"B{B}"] = {
            "unwt_degs": unwt["poly_degrees"],
            "unwt_d_reg": unwt["d_reg"],
            "unwt_froberg_d_reg": dreg_sr_unwt,
            "unwt_h_hom_tail": unwt["h_hom"][-3:],
            "unwt_expected_defect_4_B_minus_3": 4 * (B - 3),
            "wt_degs": wt["poly_degrees"],
            "wt_d_reg": wt["d_reg"],
            "wt_froberg_d_reg": dreg_sr_wt,
            "wt_generic_d_reg": gen_wt["d_reg"],
            "wt_d_solv": wt["d_solv"],
            "wt_cols_at_solv": wt["cols_at_d_solv"],
            "wt_root_recovered": wt["root_recovered"],
            "wt_hs_exact_match_froberg": wt["h_hom"] == hs_sr_wt,
        }

    elapsed = round(time.time() - t0, 2)

    checks = {
        "all_4_curves_S3_S4_vanish_and_nonvanish_ok": all_vanish_ok,
        "all_4_curves_top4_proper_intersection_e2_4_eq_xQ4": all_proper_e2_4_ok,
        "distinct_vs_repeated_coordinate_equivalence_verified": distinct_hypothesis_check_ok,
        "S3_wt_all_roots_recovered_from_rref": s3_all_recovered,
        "S3_wt_exact_froberg_semiregular_match": s3_all_match_froberg,
        "S4_unwt_projective_defect_4_B_minus_3_verified": s4_unwt_defect_matches_4_B_minus_3,
        "S4_wt_all_roots_recovered_from_rref": s4_all_wt_recovered,
        "S4_wt_exact_froberg_semiregular_match": s4_all_wt_match_froberg,
    }

    out = {
        "ok": all(checks.values()),
        "elapsed_s": elapsed,
        "curves_audited": [c["id"] for c in test_curves],
        "checks": checks,
        "compression_audit": compression_audit,
        "distinct_coord_counterexample_F5": {
            "repeated_001_remainders": rep_vals,
            "distinct_012_remainders": dist_vals,
        },
        "s3_macaulay_I001": s3_benchmarks,
        "s4_macaulay_I001": s4_benchmarks,
    }

    print(f"T-0010 completed in {elapsed}s. All checks passed: {out['ok']} ({sum(checks.values())}/{len(checks)})")
    print(f"Checks: {checks}")
    print(json.dumps(out))


if __name__ == "__main__":
    main()
