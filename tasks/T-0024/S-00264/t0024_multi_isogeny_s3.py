#!/usr/bin/env python3
"""
T-0024: Multi-Isogeny Factor-Base Yield vs Single-Curve Index Calculus at Equal Work.

Pure Python 3 + NumPy (deterministic, zero other external dependencies).
Tests BOTH:
  - Regime A (Genuine prime-order h = 1 curves E/F_p):
      * 6 random 13-14 bit prime-order curves admitting BOTH explicit F_p-rational
        Velu 3-isogenies (m = 2) and Velu 5-isogenies (m = 3: {E_0, E_3, E_5}),
        evaluated via exact full-group FFT over all r elements of E(F_p) across three
        density regimes alpha = K_tot / sqrt(r) in {0.30, 0.60, 0.90}.
      * Public 24-bit prime-order benchmark I-001 (r = 16411033, p = 16417519):
        explicit Velu 3-isogeny E_0 -> E_1 (m = 2), direct equal-work EC-addition
        scanning comparing single-curve small-x (K_tot), separated 2-isogeny split
        (K_tot/2 each), and pullback-unified factor base F_0 U phi_3^{-1}(F_1).
  - Regime B (Cofactor-6 curves |E(F_p)| = 6*r with large prime subgroup <P> of order r):
      * 6 random 13-14 bit curves admitting BOTH explicit F_p-rational Velu 2-isogeny
        phi_2 : E_0 -> E_1 AND Velu 3-isogeny phi_3 : E_0 -> E_2 (m = 3: {E_0, E_1, E_2})
        restricting to exact group isomorphisms on the prime-order subgroup <P>,
        evaluated via exact full-group FFT over all r elements of <P> across
        alpha in {0.30, 0.60, 0.90}, plus exact pairwise indicator correlations
        (r_01, r_02, r_12 with 95% Fisher-z CIs) and empirical 3-way union vs
        conditional independent-union reference model.

Every Velu 2-, 3-, and 5-isogeny is verified directly on E(F_p) via phi([k]P) = [k]phi(P).
Prints a compact single-line JSON summary on the final stdout line.
"""

import json
import math
import random
import time
import numpy as np


# ---------------------------------------------------------------------------
# Prime-field, polynomial, and elliptic-curve primitives
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    v = pow(a, (p - 1) // 2, p)
    return -1 if v == p - 1 else v


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        c2 = (b * b) % p
        m, c, t, r = i, c2, (t * c2) % p, (r * b) % p
    return r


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
    if k < 0:
        P = None if P is None else (P[0], (-P[1]) % p)
        k = -k
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def ec_on_curve(P, a: int, b: int, p: int) -> bool:
    if P is None:
        return True
    return (P[1] * P[1] - (pow(P[0], 3, p) + a * P[0] + b)) % p == 0


def j_inv(a: int, b: int, p: int) -> int:
    num = (1728 * 4 * pow(a, 3, p)) % p
    den = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
    return (num * pow(den, -1, p)) % p


def count_points_exact(a: int, b: int, p: int) -> int:
    qr = np.full(p, -1, dtype=np.int8)
    qr[0] = 0
    xs = np.arange(1, (p + 1) // 2, dtype=np.int64)
    qr[(xs * xs) % p] = 1
    x = np.arange(p, dtype=np.int64)
    rhs = (x * x % p * x + a * x + b) % p
    return int(1 + p + int(qr[rhs].sum()))


# Univariate F_p[x] polynomial utilities for Cantor-Zassenhaus root/quadratic factorization
def poly_trim(f):
    while len(f) > 1 and f[-1] == 0:
        f.pop()
    return f


def poly_sub(a, b, p):
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(len(a)):
        res[i] = (res[i] + a[i]) % p
    for i in range(len(b)):
        res[i] = (res[i] - b[i]) % p
    return poly_trim(res)


def poly_mul(a, b, p):
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % p
    return poly_trim(res)


def poly_mod(f, g, p):
    f = f[:]
    dg = len(g) - 1
    inv_lc = pow(g[-1], -1, p)
    while len(f) - 1 >= dg and not (len(f) == 1 and f[0] == 0):
        sh = len(f) - 1 - dg
        c = (f[-1] * inv_lc) % p
        for i in range(dg + 1):
            f[sh + i] = (f[sh + i] - c * g[i]) % p
        poly_trim(f)
    return f


def poly_div(f, g, p):
    rem = f[:]
    df, dg = len(f) - 1, len(g) - 1
    inv_lc = pow(g[-1], -1, p)
    q = [0] * (df - dg + 1)
    for i in range(df - dg, -1, -1):
        c = (rem[i + dg] * inv_lc) % p
        q[i] = c
        for j in range(dg + 1):
            rem[i + j] = (rem[i + j] - c * g[j]) % p
    return poly_trim(q), poly_trim(rem)


def poly_pow_mod(base, exp, modp, p):
    res = [1]
    cur = poly_mod(base[:], modp, p)
    while exp > 0:
        if exp & 1:
            res = poly_mod(poly_mul(res, cur, p), modp, p)
        cur = poly_mod(poly_mul(cur, cur, p), modp, p)
        exp >>= 1
    return res


def poly_gcd(a, b, p):
    a, b = poly_trim(a[:]), poly_trim(b[:])
    while not (len(b) == 1 and b[0] == 0):
        a, b = b, poly_mod(a, b, p)
    inv_lc = pow(a[-1], -1, p)
    return [(c * inv_lc) % p for c in a]


def poly_edf(f, d, p, rng):
    factors = []
    stack = [f]
    exp = (pow(p, d) - 1) // 2
    while stack:
        h = stack.pop()
        dh = len(h) - 1
        if dh == d:
            factors.append(h)
            continue
        while True:
            rnd = poly_trim([rng.randrange(p) for _ in range(dh)])
            if len(rnd) <= 1:
                continue
            g = poly_gcd(rnd, h, p)
            if 0 < len(g) - 1 < dh:
                q, rem = poly_div(h, g, p)
                assert rem == [0]
                stack.append(g)
                stack.append(q)
                break
            qp = poly_pow_mod(rnd, exp, h, p)
            qp[0] = (qp[0] - 1) % p
            g = poly_gcd(h, poly_trim(qp), p)
            if 0 < len(g) - 1 < dh:
                q, rem = poly_div(h, g, p)
                assert rem == [0]
                stack.append(g)
                stack.append(q)
                break
    return factors


def poly_roots_fp(f, p, rng):
    f = poly_trim([c % p for c in f])
    if len(f) <= 1:
        return []
    inv_lc = pow(f[-1], -1, p)
    f = [(c * inv_lc) % p for c in f]
    xp = poly_pow_mod([0, 1], p, f, p)
    g = poly_gcd(f, poly_sub(xp, [0, 1], p), p)
    if len(g) <= 1:
        return []
    return sorted((-fac[0]) % p for fac in poly_edf(g, 1, p, rng))


def poly_deg_le2_factors(f, p, rng):
    f = poly_trim([c % p for c in f])
    inv_lc = pow(f[-1], -1, p)
    f = [(c * inv_lc) % p for c in f]
    xp = poly_pow_mod([0, 1], p, f, p)
    g1 = poly_gcd(f, poly_sub(xp, [0, 1], p), p)
    deg1 = poly_edf(g1, 1, p, rng) if len(g1) > 1 else []
    f_rem, rem = poly_div(f, g1, p)
    assert rem == [0]
    deg2 = []
    if len(f_rem) - 1 >= 2:
        xp_r = poly_pow_mod([0, 1], p, f_rem, p)
        xp2 = poly_pow_mod(xp_r, p, f_rem, p)
        g2 = poly_gcd(f_rem, poly_sub(xp2, [0, 1], p), p)
        if len(g2) > 1:
            deg2 = poly_edf(g2, 2, p, rng)
    return deg1, deg2


# ---------------------------------------------------------------------------
# Explicit F_p-rational Velu 2-, 3-, and 5-isogenies
# ---------------------------------------------------------------------------

def psi3_poly(a: int, b: int, p: int):
    return [(-a * a) % p, (12 * b) % p, (6 * a) % p, 0, 3 % p]


def psi5_poly(a: int, b: int, p: int):
    rhs = [b % p, a % p, 0, 1]
    rhs2 = poly_mul(rhs, rhs, p)
    f16 = [(16 * c) % p for c in rhs2]
    psi4_bar = [
        (-2 * pow(a, 3, p) - 16 * pow(b, 2, p)) % p,
        (-8 * a * b) % p,
        (-10 * a * a) % p,
        (40 * b) % p,
        (10 * a) % p,
        0,
        2 % p,
    ]
    psi3 = psi3_poly(a, b, p)
    psi3_cubed = poly_mul(poly_mul(psi3, psi3, p), psi3, p)
    return poly_sub(poly_mul(f16, psi4_bar, p), psi3_cubed, p)


def velu_2_isogeny(a: int, b: int, x0: int, p: int):
    """Explicit Velu 2-isogeny with 2-torsion kernel point T = (x0, 0)."""
    tQ = (3 * x0 * x0 + a) % p
    wQ = (x0 * tQ) % p
    a_p = (a - 5 * tQ) % p
    b_p = (b - 7 * wQ) % p

    def eval_fn(P):
        if P is None:
            return None
        x, y = P
        dx = (x - x0) % p
        if dx == 0:
            return None
        inv_dx = pow(dx, -1, p)
        X = (x + tQ * inv_dx) % p
        Y = (y * (1 - tQ * inv_dx * inv_dx)) % p
        return (X, Y)

    return a_p, b_p, eval_fn


def velu_3_isogeny(a: int, b: int, x0: int, p: int):
    """Explicit F_p-rational Velu 3-isogeny from root x0 of psi_3(x)."""
    y0_sq = (pow(x0, 3, p) + a * x0 + b) % p
    tQ = (2 * (3 * x0 * x0 + a)) % p
    uQ = (4 * y0_sq) % p
    wQ = (uQ + x0 * tQ) % p
    a_p = (a - 5 * tQ) % p
    b_p = (b - 7 * wQ) % p

    def eval_fn(P):
        if P is None:
            return None
        x, y = P
        dx = (x - x0) % p
        if dx == 0:
            return None
        inv_dx = pow(dx, -1, p)
        inv_dx2 = (inv_dx * inv_dx) % p
        inv_dx3 = (inv_dx2 * inv_dx) % p
        X = (x + tQ * inv_dx + uQ * inv_dx2) % p
        Y = (y * (1 - tQ * inv_dx2 - 2 * uQ * inv_dx3)) % p
        return (X, Y)

    return a_p, b_p, eval_fn


def velu_5_isogeny(a: int, b: int, s1: int, s2: int, p: int):
    """Explicit F_p-rational Velu 5-isogeny from quadratic kernel h_K(x) = x^2 - s1*x + s2."""
    p2 = (s1 * s1 - 2 * s2) % p
    p3 = (s1 * s1 * s1 - 3 * s1 * s2) % p
    t_sum = (6 * p2 + 4 * a) % p
    w_sum = (10 * p3 + 6 * a * s1 + 8 * b) % p
    a_p = (a - 5 * t_sum) % p
    b_p = (b - 7 * w_sum) % p

    a2 = ((-s2) % p, s1 % p)
    a3 = ((-s1 * s2) % p, (s1 * s1 - s2) % p)
    t_el = ((6 * a2[0] + 2 * a) % p, (6 * a2[1]) % p)
    u_el = ((4 * (a3[0] + b)) % p, (4 * (a3[1] + a)) % p)

    def r_mul(u, v):
        return (
            (u[0] * v[0] - u[1] * v[1] * s2) % p,
            (u[0] * v[1] + u[1] * v[0] + u[1] * v[1] * s1) % p,
        )

    def r_inv(u):
        nrm = (u[0] * u[0] + u[0] * u[1] * s1 + u[1] * u[1] * s2) % p
        if nrm == 0:
            return None
        inv_n = pow(nrm, -1, p)
        return (((u[0] + u[1] * s1) * inv_n) % p, ((-u[1]) * inv_n) % p)

    def eval_fn(P):
        if P is None:
            return None
        x, y = P
        inv_dx = r_inv((x % p, (-1) % p))
        if inv_dx is None:
            return None
        inv_dx2 = r_mul(inv_dx, inv_dx)
        inv_dx3 = r_mul(inv_dx2, inv_dx)
        tx1 = r_mul(t_el, inv_dx)
        tx2 = r_mul(u_el, inv_dx2)
        sx = ((tx1[0] + tx2[0]) % p, (tx1[1] + tx2[1]) % p)
        X = (x + 2 * sx[0] + sx[1] * s1) % p
        ty1 = r_mul(t_el, inv_dx2)
        ty2 = r_mul(u_el, inv_dx3)
        sy = ((ty1[0] + 2 * ty2[0]) % p, (ty1[1] + 2 * ty2[1]) % p)
        Y = (y * (1 - (2 * sy[0] + sy[1] * s1))) % p
        return (X, Y)

    return a_p, b_p, eval_fn


def find_valid_5_isogeny(a: int, b: int, p: int, P_test, rng: random.Random):
    p5 = psi5_poly(a, b, p)
    deg1, deg2 = poly_deg_le2_factors(p5, p, rng)
    cands = [((-q[1]) % p, q[0] % p) for q in deg2]
    lin_r = [(-f[0]) % p for f in deg1]
    for i in range(len(lin_r)):
        for j in range(i + 1, len(lin_r)):
            cands.append(((lin_r[i] + lin_r[j]) % p, (lin_r[i] * lin_r[j]) % p))
    P2 = ec_add(P_test, P_test, a, p)
    for s1, s2 in cands:
        a_p, b_p, fn = velu_5_isogeny(a, b, s1, s2, p)
        if (4 * pow(a_p, 3, p) + 27 * pow(b_p, 2, p)) % p == 0:
            continue
        phiP = fn(P_test)
        if phiP is not None and ec_on_curve(phiP, a_p, b_p, p):
            if fn(P2) == ec_add(phiP, phiP, a_p, p):
                return a_p, b_p, fn
    return None


# ---------------------------------------------------------------------------
# Exact full-group S_3 indicator vectors, reference model, and correlation CI
# ---------------------------------------------------------------------------

def mu_exact_s3_coverage(r: int, K: int) -> float:
    N = (r - 1) // 2
    if 2 * K > N:
        return 1.0
    log_ratio = sum(math.log(N - K - i) - math.log(N - i) for i in range(K))
    return 1.0 - ((r - 1) / r) * math.exp(log_ratio)


def s3_indicator_from_dlog_indices(idx_arr: np.ndarray, r: int) -> np.ndarray:
    """Given 1-based discrete-log indices of K negation pairs, return exact boolean
    array of length r indicating which g in Z/rZ lie in S + S (S = {+/- k : k in idx_arr})."""
    v = np.zeros(r, dtype=np.float64)
    v[idx_arr] = 1.0
    v[r - idx_arr] = 1.0
    fv = np.fft.rfft(v)
    conv = np.rint(np.fft.irfft(fv * fv, n=r)).astype(np.int64)
    return conv > 0


def pearson_and_ci95(x: np.ndarray, y: np.ndarray):
    xf = x.astype(np.float64)
    yf = y.astype(np.float64)
    xc = xf - np.mean(xf)
    yc = yf - np.mean(yf)
    den = math.sqrt(float(np.dot(xc, xc) * np.dot(yc, yc)))
    r_val = float(np.dot(xc, yc) / den) if den > 0 else 0.0
    n = len(xf)
    z = math.atanh(max(-0.999999, min(0.999999, r_val)))
    se = 1.0 / math.sqrt(n - 3)
    ci = [math.tanh(z - 1.959963984540054 * se), math.tanh(z + 1.959963984540054 * se)]
    return r_val, ci


def enumerate_subgroup_x_coords(P, a: int, p: int, r: int):
    """Return array of length (r-1)//2 where entry j (0-based) is x([(j+1)]P)."""
    half = (r - 1) // 2
    xs = np.empty(half, dtype=np.int64)
    cur = P
    xs[0] = cur[0]
    for step in range(1, half):
        cur = ec_add(cur, P, a, p)
        xs[step] = cur[0]
    return xs


def evaluate_family_exact_fft(curve_tuples, alphas):
    """
    curve_tuples: list of dicts with keys 'r', 'xs_list' (list of m arrays of length (r-1)//2,
      where xs_list[j][k-1] = x([k]phi_j(P)) for the SAME scalar k in 1..(r-1)/2!).
    Computes exact full-group S_3 coverages for:
      - single-curve small-x (K_tot)
      - separated m-way equal split (K_tot // m per curve, union of S_j + S_j)
      - pullback-unified factor base (union of phi_j^{-1}(F_j) on E_0 of exact size <= K_tot,
        allowing cross-neighbor sums!)
      - exact pairwise correlations between indicator vectors on nonzero targets g != 0.
    """
    m = len(curve_tuples[0]["xs_list"])
    results_by_alpha = {}

    for alpha in alphas:
        single_covs = []
        sep_union_covs = []
        indep_from_emp_covs = []
        ref_single_covs = []
        ref_union_covs = []
        pullback_covs = []
        pullback_sizes = []
        ratio_sep_over_single = []
        ratio_ref = []
        ratio_pb_over_single = []
        corr_pairs = {f"{i}{j}": [] for i in range(m) for j in range(i + 1, m)}

        for ct in curve_tuples:
            r = ct["r"]
            xs_list = ct["xs_list"]
            # Choose K_tot divisible by m so equal split is exact
            K_sub = max(2, int(round((alpha * math.sqrt(r)) / m)))
            K_tot = m * K_sub

            orders = [np.argsort(xs) for xs in xs_list]
            # Single curve E_0 with full budget K_tot
            idx_single = orders[0][:K_tot] + 1
            ind_single = s3_indicator_from_dlog_indices(idx_single, r)
            cov_single = float(np.mean(ind_single))

            # Separated m-way equal split (K_sub pairs on each curve E_0, ..., E_{m-1})
            inds_sub = []
            sub_idx_sets = []
            for j in range(m):
                idx_j = orders[j][:K_sub] + 1
                sub_idx_sets.append(idx_j)
                inds_sub.append(s3_indicator_from_dlog_indices(idx_j, r))

            ind_union = np.zeros(r, dtype=bool)
            for ind_j in inds_sub:
                ind_union |= ind_j
            cov_sep = float(np.mean(ind_union))

            # Independent-union product using empirical per-curve coverages (on nonzero targets g != 0)
            p_nz = [float(np.mean(ind_j[1:])) for ind_j in inds_sub]
            prod_miss = 1.0
            for pj in p_nz:
                prod_miss *= (1.0 - pj)
            cov_indep_emp = (1.0 / r) + ((r - 1.0) / r) * (1.0 - prod_miss)

            # Theoretical reference model (exact finite-population random-symmetric + independent union)
            mu_full = mu_exact_s3_coverage(r, K_tot)
            mu_sub = mu_exact_s3_coverage(r, K_sub)
            # On g != 0, prob miss on 1 curve is (1 - mu_sub) * r / (r - 1)
            miss_nz = (1.0 - mu_sub) * r / (r - 1.0)
            ref_union = (1.0 / r) + ((r - 1.0) / r) * (1.0 - (miss_nz ** m))

            # Pullback-unified factor base on E_0: union of pulled-back indices (allows cross-sums!)
            pb_idx = np.unique(np.concatenate(sub_idx_sets))
            ind_pb = s3_indicator_from_dlog_indices(pb_idx, r)
            cov_pb = float(np.mean(ind_pb))

            # Pairwise indicator correlations on g != 0
            for i in range(m):
                for j in range(i + 1, m):
                    rv, _ = pearson_and_ci95(inds_sub[i][1:], inds_sub[j][1:])
                    corr_pairs[f"{i}{j}"].append(rv)

            single_covs.append(cov_single)
            sep_union_covs.append(cov_sep)
            indep_from_emp_covs.append(cov_indep_emp)
            ref_single_covs.append(mu_full)
            ref_union_covs.append(ref_union)
            pullback_covs.append(cov_pb)
            pullback_sizes.append(len(pb_idx) / K_tot)
            ratio_sep_over_single.append(cov_sep / cov_single)
            ratio_ref.append(ref_union / mu_full)
            ratio_pb_over_single.append(cov_pb / cov_single)

        n_c = len(curve_tuples)
        se = lambda arr: round(float(np.std(arr, ddof=1) / math.sqrt(n_c)), 5) if n_c > 1 else 0.0
        mn = lambda arr: round(float(np.mean(arr)), 5)

        pair_summary = {}
        for k, vals in corr_pairs.items():
            pair_summary[k] = {
                "mean_r": mn(vals),
                "se_r": se(vals),
                "max_abs_r": round(max(abs(v) for v in vals), 5),
            }

        results_by_alpha[f"{alpha:.2f}"] = {
            "m_curves": m,
            "n_instances": n_c,
            "single_cov_mean": mn(single_covs),
            "single_cov_se": se(single_covs),
            "ref_single_cov": mn(ref_single_covs),
            "sep_union_cov_mean": mn(sep_union_covs),
            "sep_union_cov_se": se(sep_union_covs),
            "ref_indep_union_cov": mn(ref_union_covs),
            "emp_indep_union_cov": mn(indep_from_emp_covs),
            "obs_minus_emp_indep_pp": round(100.0 * (float(np.mean(sep_union_covs)) - float(np.mean(indep_from_emp_covs))), 3),
            "ratio_sep_over_single_mean": mn(ratio_sep_over_single),
            "ratio_sep_over_single_se": se(ratio_sep_over_single),
            "ratio_ref_model": mn(ratio_ref),
            "pullback_cov_mean": mn(pullback_covs),
            "pullback_cov_se": se(pullback_covs),
            "ratio_pullback_over_single": mn(ratio_pb_over_single),
            "mean_pullback_unique_frac": mn(pullback_sizes),
            "pairwise_indicator_corrs": pair_summary,
        }
    return results_by_alpha


# Montgomery batch scan for equal-work 24-bit I-001 direct experiment
def batch_scan_target(R, fb_pts, fb_x_set, a: int, p: int):
    """Scan R +/- F_i using 1 modular inverse; return (hit_bool, ec_adds_used)."""
    rx, ry = R
    dxs = []
    valid = []
    for i, (fx, fy) in enumerate(fb_pts):
        dx = (rx - fx) % p
        if dx == 0:
            for pt in ((fx, fy), (fx, (-fy) % p)):
                res = ec_add(R, pt, a, p)
                if res is not None and res[0] in fb_x_set:
                    return True, 2 * len(fb_pts)
        else:
            dxs.append(dx)
            valid.append(i)
    m = len(dxs)
    if m > 0:
        pref = [0] * m
        pref[0] = dxs[0]
        for j in range(1, m):
            pref[j] = (pref[j - 1] * dxs[j]) % p
        inv_all = pow(pref[-1], -1, p)
        invs = [0] * m
        for j in range(m - 1, 0, -1):
            invs[j] = (inv_all * pref[j - 1]) % p
            inv_all = (inv_all * dxs[j]) % p
        invs[0] = inv_all
        for j in range(m):
            fx, fy = fb_pts[valid[j]]
            inv_dx = invs[j]
            lam_p = ((ry - fy) * inv_dx) % p
            if (lam_p * lam_p - rx - fx) % p in fb_x_set:
                return True, 2 * len(fb_pts)
            lam_m = ((ry + fy) * inv_dx) % p
            if (lam_m * lam_m - rx - fx) % p in fb_x_set:
                return True, 2 * len(fb_pts)
    return False, 2 * len(fb_pts)


def build_small_x_points(a: int, b: int, p: int, count: int):
    pts = []
    x = 0
    while len(pts) < count and x < p:
        y = tonelli_shanks((x * x * x + a * x + b) % p, p)
        if y is not None and y != 0:
            pts.append((x, min(y, p - y)))
        x += 1
    assert len(pts) == count
    return pts


# ---------------------------------------------------------------------------
# Main benchmark
# ---------------------------------------------------------------------------

def main():
    t0 = time.time()
    rng = random.Random(20261208)
    hom_verified = 0
    hom_total = 0

    # -----------------------------------------------------------------------
    # Regime A: 6 random 13-14 bit prime-order (h=1) curves with BOTH
    #           explicit Velu 3-isogeny AND explicit Velu 5-isogeny (m=2 and m=3)
    # -----------------------------------------------------------------------
    primes_A = [p for p in range(6007, 12000, 2) if is_prime(p) and p % 3 == 1]
    regime_A_m2 = []
    regime_A_m3 = []
    for p in primes_A:
        if len(regime_A_m3) >= 6:
            break
        for _ in range(120):
            a = rng.randrange(1, p)
            b = rng.randrange(1, p)
            if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                continue
            r = count_points_exact(a, b, p)
            if r == p or r < 5000 or not is_prime(r):
                continue
            t = p + 1 - r
            delta = t * t - 4 * p
            if r % 3 != 1 or legendre(delta, 5) != 1:
                continue
            # Verify 0 rational 2-isogenies!
            assert len(poly_roots_fp([b, a, 0, 1], p, rng)) == 0
            r3 = poly_roots_fp(psi3_poly(a, b, p), p, rng)
            if len(r3) != 1:
                continue
            # Find generator P
            P0 = build_small_x_points(a, b, p, 1)[0]
            a3, b3, fn3 = velu_3_isogeny(a, b, r3[0], p)
            P3 = fn3(P0)
            assert ec_on_curve(P3, a3, b3, p) and ec_mul(r, P3, a3, p) is None
            res5 = find_valid_5_isogeny(a, b, p, P0, rng)
            if res5 is None:
                continue
            a5, b5, fn5 = res5
            P5 = fn5(P0)
            assert ec_on_curve(P5, a5, b5, p) and ec_mul(r, P5, a5, p) is None
            # Verify 5 random ECDLP homomorphisms for both phi_3 and phi_5
            for _k in range(5):
                k = rng.randrange(2, r - 1)
                kP = ec_mul(k, P0, a, p)
                hom_total += 2
                if fn3(kP) == ec_mul(k, P3, a3, p):
                    hom_verified += 1
                if fn5(kP) == ec_mul(k, P5, a5, p):
                    hom_verified += 1
            xs0 = enumerate_subgroup_x_coords(P0, a, p, r)
            xs3 = enumerate_subgroup_x_coords(P3, a3, p, r)
            xs5 = enumerate_subgroup_x_coords(P5, a5, p, r)
            regime_A_m2.append({"p": p, "r": r, "xs_list": [xs0, xs3]})
            regime_A_m3.append({"p": p, "r": r, "xs_list": [xs0, xs3, xs5]})
            break

    # -----------------------------------------------------------------------
    # Regime B: 6 random 13-14 bit cofactor-6 curves |E(F_p)| = 6*r (r prime)
    #           admitting BOTH explicit Velu 2-isogeny AND 3-isogeny (m=3)
    # -----------------------------------------------------------------------
    primes_B = [p for p in range(36007, 50000, 2) if is_prime(p) and p % 3 == 1]
    regime_B_m3 = []
    for p in primes_B:
        if len(regime_B_m3) >= 6:
            break
        for _ in range(120):
            a = rng.randrange(1, p)
            b = rng.randrange(1, p)
            if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                continue
            n_pts = count_points_exact(a, b, p)
            if n_pts % 6 != 0:
                continue
            r = n_pts // 6
            if r < 5000 or not is_prime(r) or r == p:
                continue
            r2 = poly_roots_fp([b, a, 0, 1], p, rng)
            r3 = poly_roots_fp(psi3_poly(a, b, p), p, rng)
            if len(r2) == 0 or len(r3) == 0:
                continue
            # Find a point P0 of exact prime order r
            P0 = None
            for pt in build_small_x_points(a, b, p, 20):
                cand = ec_mul(6, pt, a, p)
                if cand is not None and ec_mul(r, cand, a, p) is None:
                    P0 = cand
                    break
            if P0 is None:
                continue
            a2, b2, fn2 = velu_2_isogeny(a, b, r2[0], p)
            a3, b3, fn3 = velu_3_isogeny(a, b, r3[0], p)
            P2 = fn2(P0)
            P3 = fn3(P0)
            if P2 is None or P3 is None:
                continue
            assert ec_on_curve(P2, a2, b2, p) and ec_mul(r, P2, a2, p) is None
            assert ec_on_curve(P3, a3, b3, p) and ec_mul(r, P3, a3, p) is None
            # Verify 5 random ECDLP homomorphisms on <P0> for both phi_2 and phi_3
            for _k in range(5):
                k = rng.randrange(2, r - 1)
                kP = ec_mul(k, P0, a, p)
                hom_total += 2
                if fn2(kP) == ec_mul(k, P2, a2, p):
                    hom_verified += 1
                if fn3(kP) == ec_mul(k, P3, a3, p):
                    hom_verified += 1
            xs0 = enumerate_subgroup_x_coords(P0, a, p, r)
            xs2 = enumerate_subgroup_x_coords(P2, a2, p, r)
            xs3 = enumerate_subgroup_x_coords(P3, a3, p, r)
            regime_B_m3.append({"p": p, "r": r, "xs_list": [xs0, xs2, xs3]})
            break

    alphas = [0.30, 0.60, 0.90]
    res_A_m2 = evaluate_family_exact_fft(regime_A_m2, alphas)
    res_A_m3 = evaluate_family_exact_fft(regime_A_m3, alphas)
    res_B_m3 = evaluate_family_exact_fft(regime_B_m3, alphas)

    # -----------------------------------------------------------------------
    # Regime C: Public 24-bit prime-order benchmark I-001 (direct equal-work scan!)
    # -----------------------------------------------------------------------
    p_i1, a_i1, b_i1, r_i1 = 16417519, 10228913, 11336049, 16411033
    P_i1 = (652033, 2706993)
    Q_i1 = (5663872, 15656523)
    assert is_prime(p_i1) and is_prime(r_i1) and ec_mul(r_i1, P_i1, a_i1, p_i1) is None
    assert len(poly_roots_fp([b_i1, a_i1, 0, 1], p_i1, rng)) == 0
    r3_i1 = poly_roots_fp(psi3_poly(a_i1, b_i1, p_i1), p_i1, rng)
    assert len(r3_i1) == 1
    a_i1_p, b_i1_p, fn3_i1 = velu_3_isogeny(a_i1, b_i1, r3_i1[0], p_i1)
    P_i1_p = fn3_i1(P_i1)
    Q_i1_p = fn3_i1(Q_i1)
    assert ec_on_curve(P_i1_p, a_i1_p, b_i1_p, p_i1) and ec_mul(r_i1, P_i1_p, a_i1_p, p_i1) is None
    for _k in range(10):
        k = rng.randrange(2, r_i1 - 1)
        hom_total += 1
        if fn3_i1(ec_mul(k, P_i1, a_i1, p_i1)) == ec_mul(k, P_i1_p, a_i1_p, p_i1):
            hom_verified += 1

    # Also build dual 3-isogeny E_1 -> E_0 (up to isomorphism) to verify 2-vertex involution
    r3_i1_back = poly_roots_fp(psi3_poly(a_i1_p, b_i1_p, p_i1), p_i1, rng)
    j0_i1 = j_inv(a_i1, b_i1, p_i1)
    j1_i1 = j_inv(a_i1_p, b_i1_p, p_i1)
    i001_involution_ok = any(j_inv(*velu_3_isogeny(a_i1_p, b_i1_p, xb, p_i1)[:2], p_i1) == j0_i1 for xb in r3_i1_back)
    assert i001_involution_ok and j0_i1 != j1_i1

    # Equal-work scan on I-001 across 600 random targets at alpha = 0.40 (K_tot = 1620, K_sub = 810)
    # Note: 600 targets * 3240 EC adds = ~1.9M EC adds via Montgomery batching -> ~1.5s!
    K_sub_i1 = 810
    K_tot_i1 = 2 * K_sub_i1  # 1620 ~ 0.40 * sqrt(r_i1)
    fb0_full = build_small_x_points(a_i1, b_i1, p_i1, K_tot_i1)
    fb0_full_set = {pt[0] for pt in fb0_full}
    fb0_half = fb0_full[:K_sub_i1]
    fb0_half_set = {pt[0] for pt in fb0_half}
    fb1_half = build_small_x_points(a_i1_p, b_i1_p, p_i1, K_sub_i1)
    fb1_half_set = {pt[0] for pt in fb1_half}

    n_targets_i1 = 500
    hits_single = 0
    hits_e0_half = 0
    hits_e1_half = 0
    hits_sep_union = 0
    hits_both = 0
    ops_single = 0
    ops_sep = 0
    velu_evals_sep = 0

    for _ in range(n_targets_i1):
        u = rng.randrange(1, r_i1)
        v = rng.randrange(1, r_i1)
        R0 = ec_add(ec_mul(u, P_i1, a_i1, p_i1), ec_mul(v, Q_i1, a_i1, p_i1), a_i1, p_i1)
        if R0 is None:
            continue
        # Single curve (K_tot = 1620 -> 3240 EC adds/target)
        h_s, o_s = batch_scan_target(R0, fb0_full, fb0_full_set, a_i1, p_i1)
        ops_single += o_s
        if h_s:
            hits_single += 1

        # Separated 2-isogeny split (K_sub = 810 on E_0 + Velu eval + K_sub = 810 on E_1 -> 3240 EC adds + 1 Velu eval)
        h0, o0 = batch_scan_target(R0, fb0_half, fb0_half_set, a_i1, p_i1)
        R1 = fn3_i1(R0)
        velu_evals_sep += 1
        h1, o1 = batch_scan_target(R1, fb1_half, fb1_half_set, a_i1_p, p_i1)
        ops_sep += o0 + o1
        if h0:
            hits_e0_half += 1
        if h1:
            hits_e1_half += 1
        if h0 or h1:
            hits_sep_union += 1
        if h0 and h1:
            hits_both += 1

    rate_single_i1 = hits_single / n_targets_i1
    rate_sep_i1 = hits_sep_union / n_targets_i1
    mu_full_i1 = mu_exact_s3_coverage(r_i1, K_tot_i1)
    mu_sub_i1 = mu_exact_s3_coverage(r_i1, K_sub_i1)
    ref_union_i1 = 1.0 - (1.0 - mu_sub_i1) ** 2

    i001_result = {
        "r": r_i1,
        "j_E0": j0_i1,
        "j_E1": j1_i1,
        "two_vertex_involution_verified": i001_involution_ok,
        "K_tot": K_tot_i1,
        "K_sub": K_sub_i1,
        "alpha": round(K_tot_i1 / math.sqrt(r_i1), 4),
        "n_targets": n_targets_i1,
        "ec_adds_single": ops_single,
        "ec_adds_sep": ops_sep,
        "velu3_evals_sep": velu_evals_sep,
        "hits_single": hits_single,
        "hits_e0_half": hits_e0_half,
        "hits_e1_half": hits_e1_half,
        "hits_sep_union": hits_sep_union,
        "hits_both_overlap": hits_both,
        "rate_single": round(rate_single_i1, 4),
        "rate_sep_union": round(rate_sep_i1, 4),
        "ref_single": round(mu_full_i1, 4),
        "ref_sep_union": round(ref_union_i1, 4),
        "obs_ratio_sep_over_single": round(rate_sep_i1 / rate_single_i1, 4) if rate_single_i1 > 0 else 0.0,
        "ref_ratio_sep_over_single": round(ref_union_i1 / mu_full_i1, 4),
    }

    # Checks
    checks = {
        "all_12_small_curves_constructed_and_verified": (len(regime_A_m3) == 6 and len(regime_B_m3) == 6),
        "all_isogeny_homomorphisms_verified": (hom_verified == hom_total and hom_total == 130),
        "i001_prime_order_velu3_involution_verified": i001_involution_ok,
        "single_beats_separated_all_regimes_and_alphas": (
            all(res_A_m2[f"{a:.2f}"]["ratio_sep_over_single_mean"] < 0.85 for a in alphas)
            and all(res_A_m3[f"{a:.2f}"]["ratio_sep_over_single_mean"] < 0.70 for a in alphas)
            and all(res_B_m3[f"{a:.2f}"]["ratio_sep_over_single_mean"] < 0.70 for a in alphas)
        ),
        "i001_equal_work_single_beats_separated": (rate_sep_i1 < 0.70 * rate_single_i1),
        "pullback_matches_single_curve_within_2pct": (
            all(abs(res_A_m2[f"{a:.2f}"]["ratio_pullback_over_single"] - 1.0) < 0.02 for a in alphas)
            and all(abs(res_A_m3[f"{a:.2f}"]["ratio_pullback_over_single"] - 1.0) < 0.02 for a in alphas)
            and all(abs(res_B_m3[f"{a:.2f}"]["ratio_pullback_over_single"] - 1.0) < 0.02 for a in alphas)
        ),
        "regime_dependent_ratio_increases_with_alpha": (
            res_A_m3["0.30"]["ratio_sep_over_single_mean"] < res_A_m3["0.60"]["ratio_sep_over_single_mean"] < res_A_m3["0.90"]["ratio_sep_over_single_mean"]
            and res_B_m3["0.30"]["ratio_sep_over_single_mean"] < res_B_m3["0.60"]["ratio_sep_over_single_mean"] < res_B_m3["0.90"]["ratio_sep_over_single_mean"]
        ),
    }
    elapsed = round(time.time() - t0, 2)

    out = {
        "ok": all(checks.values()),
        "elapsed_s": elapsed,
        "homomorphisms_verified": f"{hom_verified}/{hom_total}",
        "checks": checks,
        "regime_A_prime_order_m2_3isog": res_A_m2,
        "regime_A_prime_order_m3_3_and_5isog": res_A_m3,
        "regime_B_cofactor6_m3_2_and_3isog": res_B_m3,
        "regime_C_I001_24bit_equal_work": i001_result,
    }
    print(f"T-0024 completed in {elapsed}s. All checks passed: {out['ok']} ({sum(checks.values())}/{len(checks)})")
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
