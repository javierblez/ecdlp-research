#!/usr/bin/env python3
"""
T-0006 Reproducible Experiment:
Hidden-Number / Partial-Scalar Lattice Calibration (HNP-LLL), Coppersmith Small-Root Bounds
on Semaev S_3_sym(e_1, e_2; x_Q) = 0 (mod p), and 2D Lattice-Projected Rational-Height
Factor Bases on General Prime-Order Elliptic Curves E/F_p.

Pure Python 3 standard library only, deterministic for any --seed.
Uses exact arbitrary-precision integer LLL (Cohen Algorithm 2.6.7 / de Weger, delta = 99/100)
with zero floating-point error and independent exact Lovasz verification.
Final stdout line is a single-line JSON object matching reproduce.expected.
"""

import argparse
import json
import math
import random
import time


# ---------------------------------------------------------------------------
# Elliptic Curve Arithmetic over F_p
# ---------------------------------------------------------------------------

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
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    if k < 0:
        k = -k
        P = None if P is None else (P[0], (-P[1]) % p)
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def is_probable_prime(n):
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29):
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


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) >> 1, p)
    return -1 if r == p - 1 else r


def tonelli_shanks(n, p):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if (p & 3) == 3:
        return pow(n, (p + 1) >> 2, p)
    q, s = p - 1, 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) >> 1, p)
    while t != 1:
        i, t2 = 1, (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        c2 = (b * b) % p
        m, c, t, r = i, c2, (t * c2) % p, (r * b) % p
    return r


# ---------------------------------------------------------------------------
# Exact Arbitrary-Precision Integer LLL (Cohen Algorithm 2.6.7 / de Weger)
# Zero floating-point error, zero Fraction GCD overhead, 100% Lovasz exact.
# ---------------------------------------------------------------------------

def _int_gram_schmidt(b):
    """Exact integer Gram-Schmidt determinants d[0..n] and off-diagonals lam[i][j]."""
    n = len(b)
    lam = [[0] * n for _ in range(n)]
    d = [0] * (n + 1)
    d[0] = 1
    for i in range(n):
        bi = b[i]
        for j in range(i + 1):
            bj = b[j]
            u = sum(x * y for x, y in zip(bi, bj))
            for k in range(j):
                u = (d[k + 1] * u - lam[i][k] * lam[j][k]) // d[k]
            if j < i:
                lam[i][j] = u
            else:
                d[i + 1] = u
    return lam, d


def verify_lovasz_exact(b, num=99, den=100):
    """Independent exact integer verification of size-reduction and Lovasz condition."""
    lam, d = _int_gram_schmidt(b)
    n = len(b)
    for i in range(n):
        if d[i + 1] <= 0:
            return False
        for j in range(i):
            if 2 * abs(lam[i][j]) > d[j + 1]:
                return False
    for k in range(1, n):
        if den * (d[k + 1] * d[k - 1] + lam[k][k - 1] * lam[k][k - 1]) < num * d[k] * d[k]:
            return False
    return True


def lll_reduce(basis_in, num=99, den=100):
    """Exact integer LLL (Cohen Algorithm 2.6.7 / de Weger, delta = num/den)."""
    b = [row[:] for row in basis_in]
    n = len(b)
    m = len(b[0])
    lam, d = _int_gram_schmidt(b)

    def red(k, l):
        if 2 * abs(lam[k][l]) > d[l + 1]:
            q = (2 * lam[k][l] + d[l + 1]) // (2 * d[l + 1])
            bk = b[k]
            bl = b[l]
            for c in range(m):
                bk[c] -= q * bl[c]
            lam[k][l] -= q * d[l + 1]
            for i in range(l):
                lam[k][i] -= q * lam[l][i]

    k = 1
    while k < n:
        red(k, k - 1)
        if den * (d[k + 1] * d[k - 1] + lam[k][k - 1] * lam[k][k - 1]) < num * d[k] * d[k]:
            b[k], b[k - 1] = b[k - 1], b[k]
            for j in range(k - 1):
                lam[k][j], lam[k - 1][j] = lam[k - 1][j], lam[k][j]
            lam_old = lam[k][k - 1]
            B_new = (d[k - 1] * d[k + 1] + lam_old * lam_old) // d[k]
            for i in range(k + 1, n):
                t = lam[i][k]
                lam[i][k] = (d[k + 1] * lam[i][k - 1] - lam_old * t) // d[k]
                lam[i][k - 1] = (B_new * t + lam_old * lam[i][k]) // d[k + 1]
            d[k] = B_new
            k = max(k - 1, 1)
        else:
            for l in range(k - 2, -1, -1):
                red(k, l)
            k += 1
    return b


def root_hermite_factor(reduced_basis, log2_det):
    """Compute empirical root-Hermite factor delta_0 = (||b_1||_2 / det^(1/d))^(1/d)."""
    d = len(reduced_basis)
    norm_sq = sum(x * x for x in reduced_basis[0])
    if norm_sq == 0:
        return 1.0
    log2_norm = 0.5 * math.log2(norm_sq)
    return 2.0 ** ((log2_norm - log2_det / d) / d)


# ---------------------------------------------------------------------------
# Benchmark Curves (Platform I-002, I-004, I-006 + secp128r1)
# ---------------------------------------------------------------------------

CURVES = [
    {
        "name": "I-002 (30-bit r)",
        "p": 2705429201,
        "a": 2326774431,
        "b": 562455903,
        "r": 676359617,
        "P": (1058556315, 2126765909),
    },
    {
        "name": "I-004 (48-bit r)",
        "p": 162565009918319,
        "a": 51543341338057,
        "b": 3593586202510,
        "r": 162565010571311,
        "P": (146783578916760, 128173698899628),  # will verify/pick valid point on curve
    },
    {
        "name": "I-006 (62-bit r)",
        "p": 12620201406972129989,
        "a": 12219958521592574080,
        "b": 1278488562713691084,
        "r": 3155050351689503713,
        "P": None,
    },
    {
        "name": "secp128r1 (128-bit r)",
        "p": 0xFFFFFFFDFFFFFFFFFFFFFFFFFFFFFFFF,
        "a": 0xFFFFFFFDFFFFFFFFFFFFFFFFFFFFFFFC,
        "b": 0xE87579C11079F43DD824993C2CEE5ED3,
        "r": 0xFFFFFFFE0000000075A30D1B9038A115,
        "P": (0x161FF7528B899B2D0C28607CA52C5B86, 0xCF5AC8395BAFEB13C02DA292DDED7A83),
    },
]


def ensure_base_point(curve):
    p, a, b, r = curve["p"], curve["a"], curve["b"], curve["r"]
    P = curve.get("P")
    if P is not None:
        x, y = P
        if (y * y - (x * x * x + a * x + b)) % p == 0 and ec_mul(r, P, a, p) is None:
            return P
    # Find valid generator of order r (using cofactor h = round((p+1)/r))
    h = max(1, round((p + 1) / r))
    for x in range(1, 200):
        rhs = (x * x * x + a * x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None and y != 0:
            cand = ec_mul(h, (x, y), a, p)
            if cand is not None and ec_mul(r, cand, a, p) is None:
                return cand
    raise RuntimeError(f"Could not find base point for {curve['name']}")


# ---------------------------------------------------------------------------
# Experiment 1: HNP-LLL Partial-Scalar Leakage Calibration
# ---------------------------------------------------------------------------

def solve_hnp_lll(r, t_list, u_list, leaked_bits, B_bits):
    """
    Centered Kannan-embedding HNP lattice for congruences:
        k_i = t_i * n + u_i (mod r),   0 <= k_i < 2^(B_bits - leaked_bits).
    Centering: e_i = k_i - K in [-K, K], where K = 2^(B_bits - leaked_bits - 1).
    Use compact integer scaling W = 2^(leaked_bits + 1) ~= r / K so every target entry is ~ r:
      rows 0..m-1 : [0, ..., W*r, ..., 0, 0, 0]
      row m       : [W*t_0, ..., W*t_{m-1}, 1, 0]
      row m+1     : [W*u'_0, ..., W*u'_{m-1}, 0, W*K]   where u'_i = (u_i - K) mod r
    Target vector: v = (W*e_0, ..., W*e_{m-1}, n, W*K), with ||v||_inf <= W*K ~= r.
    """
    m = len(t_list)
    K = max(1, 1 << max(0, B_bits - leaked_bits - 1))
    W = 1 << (leaked_bits + 1)
    d = m + 2
    basis = [[0] * d for _ in range(d)]
    Wr = W * r
    for i in range(m):
        basis[i][i] = Wr
    for i in range(m):
        basis[m][i] = W * (t_list[i] % r)
    basis[m][m] = 1
    for i in range(m):
        u_cent = (u_list[i] - K) % r
        basis[m + 1][i] = W * u_cent
    basis[m + 1][m + 1] = W * K

    red = lll_reduce(basis)

    target_last = W * K
    candidates = []
    for row in red:
        if abs(row[m + 1]) == target_last:
            sgn = 1 if row[m + 1] == target_last else -1
            cand = (sgn * row[m]) % r
            candidates.append(cand)
    return candidates, red


def calibrate_root_hermite(rng):
    """Measure unplanted LLL root-Hermite factor delta_0 = (||b_1||_2 / det^(1/d))^(1/d)
    on random homogeneous q-ary HNP lattices (no planted short vector) across d = 10..26."""
    q = CURVES[1]["r"]  # 48-bit prime modulus
    rows = []
    for d in (10, 14, 18, 22, 26):
        m = d - 1
        d0s = []
        for _ in range(3):
            basis = [[0] * d for _ in range(d)]
            for i in range(m):
                basis[i][i] = q
            for i in range(m):
                basis[m][i] = rng.randrange(1, q)
            basis[m][m] = 1
            log2_det = m * math.log2(q)
            red = lll_reduce(basis)
            d0s.append(root_hermite_factor(red, log2_det))
        rows.append({"dim": d, "mean_delta0": round(sum(d0s) / len(d0s), 5)})
    return rows


def run_hnp_calibration(rng):
    results = []
    all_recovered_verified = True
    lovasz_checked = 0
    lovasz_passed = 0

    # Sample configs: (curve_idx, m_values, trials_per_point)
    configs = [
        (0, [4, 8, 12], 8),      # I-002 (30-bit r)
        (1, [4, 8, 12, 16], 6),  # I-004 (48-bit r)
        (2, [4, 8, 12, 16], 5),  # I-006 (62-bit r)
        (3, [8, 12, 16], 3),     # secp128r1 (128-bit r)
    ]

    for cidx, m_list, trials in configs:
        c = CURVES[cidx]
        p, a, r = c["p"], c["a"], c["r"]
        P = ensure_base_point(c)
        B = r.bit_length()
        curve_rows = []

        for m in m_list:
            base_l = max(1, B // m)
            l_grid = sorted(set(l for l in range(max(1, base_l - 1), min(B - 2, base_l + 5))))
            sweep = []
            thresh_50 = None
            thresh_90 = None

            for l_bits in l_grid:
                hits = 0
                K_bound = 1 << max(1, B - l_bits)
                for tr in range(trials):
                    n_secret = rng.randrange(2, r - 1)
                    Q = ec_mul(n_secret, P, a, p)
                    t_list = [rng.randrange(1, r) for _ in range(m)]
                    k_list = [rng.randrange(0, K_bound) for _ in range(m)]
                    u_list = [(k_list[i] - t_list[i] * n_secret) % r for i in range(m)]

                    cands, red = solve_hnp_lll(r, t_list, u_list, l_bits, B)

                    # Exact integer Lovasz verification on one basis per (curve, m)
                    if tr == 0 and l_bits == base_l + 2:
                        lovasz_checked += 1
                        if verify_lovasz_exact(red):
                            lovasz_passed += 1

                    found = False
                    for cand in cands:
                        if cand == n_secret:
                            if ec_mul(cand, P, a, p) != Q:
                                all_recovered_verified = False
                            found = True
                            break
                    if found:
                        hits += 1

                rate = hits / trials
                if thresh_50 is None and rate >= 0.5:
                    thresh_50 = l_bits
                if thresh_90 is None and rate >= 0.9:
                    thresh_90 = l_bits
                sweep.append({"l": l_bits, "rate": round(rate, 3)})
                if rate == 1.0 and len(sweep) >= 2 and sweep[-2]["rate"] == 1.0:
                    break

            it_bound = B / m
            curve_rows.append({
                "m": m,
                "dim": m + 2,
                "B_over_m_IT": round(it_bound, 2),
                "emp_l_50pct": thresh_50,
                "emp_l_90pct": thresh_90,
                "excess_over_IT_bits": None if thresh_90 is None else round(thresh_90 - it_bound, 2),
                "sweep": sweep,
            })

        results.append({
            "curve": c["name"],
            "B_bits": B,
            "rows": curve_rows,
        })

    hermite_rows = calibrate_root_hermite(rng)
    high_dim_d0 = [row["mean_delta0"] for row in hermite_rows if row["dim"] >= 18]
    return {
        "curves": results,
        "root_hermite_calibration": hermite_rows,
        "all_recovered_dlogs_verified_on_EC": all_recovered_verified,
        "lovasz_exact_checked": lovasz_checked,
        "lovasz_exact_passed": lovasz_passed,
        "mean_delta0_dim_ge_18": round(sum(high_dim_d0) / len(high_dim_d0), 5),
    }


# ---------------------------------------------------------------------------
# Experiment 2: Bivariate Coppersmith Small-Root LLL on Semaev S_3_sym(e_1, e_2; x_Q)
# ---------------------------------------------------------------------------

def poly2_mul(A, B):
    R = {}
    for (i1, j1), v1 in A.items():
        for (i2, j2), v2 in B.items():
            k = (i1 + i2, j1 + j2)
            R[k] = R.get(k, 0) + v1 * v2
    return {k: v for k, v in R.items() if v != 0}


def poly2_eval(poly, e1, e2):
    tot = 0
    for (i, j), v in poly.items():
        tot += v * (e1 ** i) * (e2 ** j)
    return tot


def build_S3_sym_poly(a, b, c, p):
    """Exact monic S_3_sym(e1, e2; c) = e2^2 - 2c e1 e2 + c^2 e1^2 - (4c^2+2a) e2 - (2ac+4b) e1 + (a^2-4bc) mod p."""
    raw = {
        (0, 2): 1,
        (1, 1): (-2 * c) % p,
        (2, 0): (c * c) % p,
        (0, 1): (-(4 * c * c + 2 * a)) % p,
        (1, 0): (-(2 * a * c + 4 * b)) % p,
        (0, 0): (a * a - 4 * b * c) % p,
    }
    return {k: v for k, v in raw.items() if v != 0}


def coppersmith_S3_sym_test(F_poly, p, E1, E2, k_shift, true_e1, true_e2):
    """
    Build the exact simplex Howgrave-Graham shift lattice M_k = {(u1, u2) : u1 + u2 <= 2k}
    for F(e1, e2) = S_3_sym(e1, e2; x_Q) = 0 (mod p):
      For each (u1, u2) in M_k, let i = u2 // 2, j2 = u2 - 2*i, j1 = u1.
      Shift polynomial: g_{u1,u2}(e1, e2) = e1^{j1} * e2^{j2} * F(e1, e2)^i * p^{k - i}.
    Run exact-Fraction LLL on the scaled lattice (col (u1, u2) scaled by E1^{u1} * E2^{u2}),
    and check whether the shortest reduced vectors vanish EXACTLY over Z at (true_e1, true_e2)
    (and whether at least 2 linearly independent polynomials vanish over Z!).
    """
    monoms = [(u1, u2) for u1 in range(2 * k_shift + 1) for u2 in range(2 * k_shift + 1 - u1)]
    monoms.sort(key=lambda t: (t[0] + t[1], t[1], t[0]))
    idx_map = {m: i for i, m in enumerate(monoms)}
    dim = len(monoms)

    # Precompute powers F^i
    F_pows = [{(0, 0): 1}]
    for _ in range(k_shift):
        F_pows.append(poly2_mul(F_pows[-1], F_poly))

    scales = [E1 ** u1 * E2 ** u2 for (u1, u2) in monoms]
    basis = [[0] * dim for _ in range(dim)]
    for row_idx, (u1, u2) in enumerate(monoms):
        i_pow = u2 // 2
        j1 = u1
        j2 = u2 - 2 * i_pow
        p_pow = p ** (k_shift - i_pow)
        Fi = F_pows[i_pow]
        for (a1, a2), coeff in Fi.items():
            col = idx_map[(a1 + j1, a2 + j2)]
            basis[row_idx][col] = coeff * p_pow * scales[col]

    # Exact integer LLL (Cohen Alg. 2.6.7) for both k=1 (dim 6, ~2ms) and k=2 (dim 15, ~70ms)
    red = lll_reduce(basis)

    # Count how many shortest vectors give polynomials vanishing EXACTLY over Z at (true_e1, true_e2)
    # and check the Howgrave-Graham L1/L2 norm condition ||g(E1*x, E2*y)||_1 < p^k
    pk = p ** k_shift
    vanishing_polys = 0
    hg_norm_satisfied = 0
    for row in red[:4]:
        poly = {}
        l1_norm = 0
        for col, val in enumerate(row):
            if val != 0:
                l1_norm += abs(val)
                poly[monoms[col]] = val // scales[col]
        if poly and poly2_eval(poly, true_e1, true_e2) == 0:
            vanishing_polys += 1
        if l1_norm < pk:
            hg_norm_satisfied += 1

    return vanishing_polys, hg_norm_satisfied


def run_coppersmith_S3_calibration(rng):
    c = CURVES[1]  # I-004 (48-bit prime field p)
    p, a, b = c["p"], c["a"], c["b"]
    log2_p = math.log2(p)

    # Plant genuine small-x curve points P1=(x1, y1), P2=(x2, y2) with 0 < x1, x2 < X = p^beta
    betas = [0.06, 0.075, 0.09, 0.105, 0.12, 0.14, 0.16]
    trials_per_beta = 4
    rows = []

    for beta in betas:
        X = max(4, int(p ** beta))
        E1 = 2 * X
        E2 = X * X
        k1_two_polys = 0
        k2_two_polys = 0
        k1_hg_ok = 0
        k2_hg_ok = 0

        for _ in range(trials_per_beta):
            # Find two distinct points with x1, x2 < X
            pts = []
            while len(pts) < 2:
                x = rng.randrange(1, X)
                rhs = (x * x * x + a * x + b) % p
                y = tonelli_shanks(rhs, p)
                if y is not None and y != 0 and all(pt[0] != x for pt in pts):
                    pts.append((x, y))
            P1, P2 = pts
            Q = ec_add(P1, P2, a, p)
            xQ = Q[0]
            e1_true = P1[0] + P2[0]
            e2_true = P1[0] * P2[0]
            F_poly = build_S3_sym_poly(a, b, xQ, p)
            assert poly2_eval(F_poly, e1_true, e2_true) % p == 0

            v1, hg1 = coppersmith_S3_sym_test(F_poly, p, E1, E2, 1, e1_true, e2_true)
            v2, hg2 = coppersmith_S3_sym_test(F_poly, p, E1, E2, 2, e1_true, e2_true)
            if v1 >= 2:
                k1_two_polys += 1
            if v2 >= 2:
                k2_two_polys += 1
            if hg1 >= 2:
                k1_hg_ok += 1
            if hg2 >= 2:
                k2_hg_ok += 1

        rows.append({
            "beta": beta,
            "X_bits": round(beta * log2_p, 2),
            "k1_dim6_exact_recovery_rate": round(k1_two_polys / trials_per_beta, 3),
            "k1_hg_norm_rate": round(k1_hg_ok / trials_per_beta, 3),
            "k2_dim15_exact_recovery_rate": round(k2_two_polys / trials_per_beta, 3),
            "k2_hg_norm_rate": round(k2_hg_ok / trials_per_beta, 3),
        })

    return {
        "curve": c["name"],
        "p_bits": round(log2_p, 2),
        "theoretical_k1_beta": round(1.0 / 12.0, 5),
        "theoretical_k2_beta": round(7.0 / 60.0, 5),
        "theoretical_asymptotic_beta_star": round(1.0 / 6.0, 5),
        "existence_threshold_beta": 0.5,
        "exponent_gap": round(0.5 - 1.0 / 6.0, 5),
        "rows": rows,
    }


# ---------------------------------------------------------------------------
# Experiment 3: 2D Lattice-Projected Rational-Height vs Small-x Factor Bases
# ---------------------------------------------------------------------------

def gauss_2d_shortest_ratio(x, p):
    """2D Gauss lattice reduction on L = {(p, 0), (x, 1)} to find min max(|u|, |v|) with u = x*v (mod p)."""
    u1, v1 = p, 0
    u2, v2 = x % p, 1
    while True:
        n1 = u1 * u1 + v1 * v1
        n2 = u2 * u2 + v2 * v2
        if n2 < n1:
            u1, v1, u2, v2 = u2, v2, u1, v1
            n1, n2 = n2, n1
        dot = u1 * u2 + v1 * v2
        if 2 * abs(dot) <= n1:
            break
        q = (2 * dot + n1) // (2 * n1) if dot >= 0 else -((2 * (-dot) + n1) // (2 * n1))
        if q == 0:
            break
        nu2 = u2 - q * u1
        nv2 = v2 - q * v1
        if nu2 * nu2 + nv2 * nv2 >= n2:
            break
        u2, v2 = nu2, nv2
    return max(abs(u1), abs(v1))


def additive_energy_and_coverage(F_pts, r, a, p):
    """Exact pair-sum histogram -> exact S_3 coverage rho_2 and exact additive energy E(F)."""
    counts = {}
    B = len(F_pts)
    for i in range(B):
        for j in range(B):
            S = ec_add(F_pts[i], F_pts[j], a, p)
            counts[S] = counts.get(S, 0) + 1
    energy = sum(c * c for c in counts.values())
    # Exact random expectation for a negation-symmetric subset F = -F of size B in Z/rZ:
    # c(O) = B contributes B^2; remaining B(B-2)/2 unordered off-diagonal pairs (weight 2)
    # and B diagonal pairs (weight 1) distributed uniformly across r - 1 nonzero elements.
    e_rand_sym = (
        B * B
        + ((B * (B - 1)) ** 2) / (r - 1)
        + (1.0 - 1.0 / (r - 1)) * (2 * B * B - 3 * B)
    )
    coverage = (len(counts) - (1 if None in counts else 0)) / r
    return coverage, energy / e_rand_sym


def run_lattice_factor_base_experiment(rng):
    """Compare equal-size small-x interval vs 2D Gauss rational-height factor bases on 4 random 11-12 bit prime-order curves."""
    rows = []
    for target_bits in (11, 11, 12, 12):
        # Generate small prime-order curve
        lo, hi = 1 << (target_bits - 1), (1 << target_bits) - 1
        curve = None
        while curve is None:
            p = rng.randrange(lo | 1, hi, 2)
            if not is_probable_prime(p):
                continue
            for _ in range(15):
                a = rng.randrange(1, p)
                b = rng.randrange(1, p)
                if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                    continue
                pts = []
                for x in range(p):
                    rhs = (x * x * x + a * x + b) % p
                    if rhs == 0:
                        pts.append((x, 0))
                    elif legendre(rhs, p) == 1:
                        y = tonelli_shanks(rhs, p)
                        pts.append((x, y))
                        pts.append((x, p - y))
                r = len(pts) + 1
                if r != p and is_probable_prime(r):
                    curve = (p, a, b, r, pts)
                    break

        p, a, b, r, pts = curve
        # Target size B ~= 1.2 * sqrt(r) (even, since +/- pairs)
        target_B = 2 * max(4, int(0.6 * math.sqrt(r)))

        # 1. Small-x interval factor base: smallest target_B points by x
        pts_by_x = sorted(pts, key=lambda pt: (pt[0], pt[1]))
        F_int = pts_by_x[:target_B]

        # 2. 2D Gauss rational-height factor base: smallest target_B points by min max(|u|, |v|) with u = x*v mod p
        pts_by_rat = sorted(pts, key=lambda pt: (gauss_2d_shortest_ratio(pt[0], p), pt[0], pt[1]))
        F_rat = pts_by_rat[:target_B]

        cov_int, rhoE_int = additive_energy_and_coverage(F_int, r, a, p)
        cov_rat, rhoE_rat = additive_energy_and_coverage(F_rat, r, a, p)
        rows.append({
            "p": p,
            "r": r,
            "B": target_B,
            "small_x_cov_rho2": round(cov_int, 4),
            "small_x_norm_energy": round(rhoE_int, 4),
            "rat_height_cov_rho2": round(cov_rat, 4),
            "rat_height_norm_energy": round(rhoE_rat, 4),
        })

    mean_cov_int = sum(x["small_x_cov_rho2"] for x in rows) / len(rows)
    mean_cov_rat = sum(x["rat_height_cov_rho2"] for x in rows) / len(rows)
    mean_e_int = sum(x["small_x_norm_energy"] for x in rows) / len(rows)
    mean_e_rat = sum(x["rat_height_norm_energy"] for x in rows) / len(rows)
    return {
        "rows": rows,
        "mean_small_x_cov": round(mean_cov_int, 4),
        "mean_rat_height_cov": round(mean_cov_rat, 4),
        "mean_small_x_norm_energy": round(mean_e_int, 4),
        "mean_rat_height_norm_energy": round(mean_e_rat, 4),
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, default=20260406)
    args = ap.parse_args()
    t0 = time.time()
    rng = random.Random(args.seed)

    hnp = run_hnp_calibration(rng)
    copp = run_coppersmith_S3_calibration(rng)
    lfb = run_lattice_factor_base_experiment(rng)

    elapsed_s = round(time.time() - t0, 2)

    # Check sharp Coppersmith phase transition: k=1 recovers at beta=0.06, fails at beta>=0.09;
    # k=2 recovers at beta<=0.105, fails at beta>=0.14.
    copp_by_beta = {row["beta"]: row for row in copp["rows"]}
    copp_transition_ok = (
        copp_by_beta[0.06]["k1_dim6_exact_recovery_rate"] == 1.0
        and copp_by_beta[0.105]["k1_dim6_exact_recovery_rate"] == 0.0
        and copp_by_beta[0.105]["k2_dim15_exact_recovery_rate"] == 1.0
        and copp_by_beta[0.14]["k2_dim15_exact_recovery_rate"] == 0.0
    )

    # Predict 256-bit pure-LLL minimum leakage l_min(256) ~= 2*sqrt(256 * log2(delta_0))
    d0 = hnp["mean_delta0_dim_ge_18"]
    l_min_256 = round(2.0 * math.sqrt(256.0 * max(1e-6, math.log2(max(1.001, d0)))), 2)

    summary = {
        "ok": (
            hnp["all_recovered_dlogs_verified_on_EC"]
            and hnp["lovasz_exact_checked"] > 0
            and hnp["lovasz_exact_passed"] == hnp["lovasz_exact_checked"]
            and copp_transition_ok
            and 0.85 <= lfb["mean_rat_height_norm_energy"] <= 1.25
        ),
        "all_recovered_dlogs_verified_on_EC": hnp["all_recovered_dlogs_verified_on_EC"],
        "lovasz_exact_passed": hnp["lovasz_exact_passed"],
        "lovasz_exact_checked": hnp["lovasz_exact_checked"],
        "mean_root_hermite_delta0": d0,
        "predicted_l_min_256bit_pure_LLL": l_min_256,
        "coppersmith_S3_transition_verified": copp_transition_ok,
        "mean_small_x_cov": lfb["mean_small_x_cov"],
        "mean_rat_height_cov": lfb["mean_rat_height_cov"],
        "mean_rat_height_norm_energy": lfb["mean_rat_height_norm_energy"],
        "elapsed_s": elapsed_s,
    }

    print("=== DETAILED RESULTS ===")
    print(json.dumps({
        "hnp_calibration": hnp,
        "coppersmith_S3_sym": copp,
        "lattice_factor_base": lfb,
    }, indent=2))
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
