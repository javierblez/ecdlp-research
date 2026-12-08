#!/usr/bin/env python3
"""
T-0006 Experiment: Hidden-Number / Partial-Scalar Lattice Calibration (HNP-LLL),
Bivariate Coppersmith Small-Root Bounds on the 3rd Semaev Summation Polynomial S_3,
and Lattice-Projected Rational-Height Factor Bases on General Prime-Order E(F_p).

Self-contained pure Python + NumPy implementation using lazy unit-GS floating-point-guided
exact arbitrary-precision integer LLL (Nguyen-Stehle L^2 style) verified against Lovasz
and size-reduction criteria. Prints a compact single-line JSON summary on final stdout line.
"""

import json
import math
import random
import time
from collections import defaultdict
import numpy as np


# =============================================================================
# 1. Fast Exact-Integer-Update LLL with Lazy Per-Row Scaled Unit Gram-Schmidt
# =============================================================================

def int_dot(u, v) -> int:
    s = 0
    for a, b in zip(u, v):
        s += a * b
    return s


def round_div(num: int, den: int) -> int:
    if num >= 0:
        return (2 * num + den) // (2 * den)
    return -((2 * (-num) + den) // (2 * den))


def int_to_scaled_float_row(row):
    """Convert arbitrary-precision int row to (float64 ndarray, shift_bits) with no overflow."""
    m = max((abs(x) for x in row), default=0)
    if m == 0:
        return np.zeros(len(row), dtype=np.float64), 0
    sh = max(0, m.bit_length() - 52)
    if sh == 0:
        return np.array([float(x) for x in row], dtype=np.float64), 0
    return np.array([float(x >> sh) for x in row], dtype=np.float64), sh


def lll_fp(basis, delta: float = 0.99, max_loops: int = 80000):
    """
    Fast floating-point-guided exact integer LLL (Nguyen-Stehle L^2 style).
    All basis operations use exact Python big integers; Gram-Schmidt stores unit
    float64 vectors Bstar_u[i] and log2(||b_i*||) with lazy single-row updates,
    preventing overflow/underflow even on 400-bit Coppersmith matrices.
    """
    n = len(basis)
    m = len(basis[0])
    b = [list(row) for row in basis]
    if n <= 1:
        return b

    Bstar_u = np.zeros((n, m), dtype=np.float64)
    log2_norm = np.zeros(n, dtype=np.float64)
    mu = np.zeros((n, n), dtype=np.float64)
    valid_up_to = 0  # rows 0 .. valid_up_to - 1 have up-to-date GS

    def compute_row_gs(i: int):
        vf, sh = int_to_scaled_float_row(b[i])
        v = vf.copy()
        for j in range(i):
            proj = float(np.dot(v, Bstar_u[j]))
            v -= proj * Bstar_u[j]
            diff_exp = sh - log2_norm[j]
            if proj == 0.0:
                mu[i, j] = 0.0
            elif abs(diff_exp) < 900.0:
                mu[i, j] = proj * (2.0 ** diff_exp)
            else:
                mu[i, j] = math.copysign(
                    math.exp(math.log(abs(proj)) + diff_exp * math.log(2.0)), proj
                )
        # Second MGS pass for numerical orthogonality when cancellation occurs
        nrm0 = float(np.linalg.norm(vf))
        nrm = float(np.linalg.norm(v))
        if nrm < 0.25 * nrm0:
            for j in range(i):
                corr = float(np.dot(v, Bstar_u[j]))
                if corr != 0.0:
                    v -= corr * Bstar_u[j]
                    diff_exp = sh - log2_norm[j]
                    if abs(diff_exp) < 900.0:
                        mu[i, j] += corr * (2.0 ** diff_exp)
            nrm = float(np.linalg.norm(v))
        if nrm == 0.0:
            Bstar_u[i] = 0.0
            log2_norm[i] = -1e9
        else:
            Bstar_u[i] = v / nrm
            log2_norm[i] = sh + math.log2(nrm)

    def ensure_gs(up_to: int):
        nonlocal valid_up_to
        while valid_up_to <= up_to:
            compute_row_gs(valid_up_to)
            valid_up_to += 1

    ensure_gs(1)
    k = 1
    loops = 0
    while k < n and loops < max_loops:
        loops += 1
        ensure_gs(k)

        # Multi-pass Babai size reduction of row k against j = k-1 .. 0
        for _ in range(30):
            changed = False
            for j in range(k - 1, -1, -1):
                m_kj = mu[k, j]
                if abs(m_kj) > 0.500001:
                    q = int(round(m_kj)) if abs(m_kj) < 1e15 else int(m_kj)
                    if q != 0:
                        bk = b[k]
                        bj = b[j]
                        for c in range(m):
                            bk[c] -= q * bj[c]
                        changed = True
                        for jj in range(j):
                            mu[k, jj] -= q * mu[j, jj]
                        mu[k, j] -= q
            if not changed:
                break
            compute_row_gs(k)

        rhs_factor = delta - mu[k, k - 1] ** 2
        if rhs_factor > 0.0 and 2.0 * (log2_norm[k] - log2_norm[k - 1]) < math.log2(rhs_factor):
            b[k], b[k - 1] = b[k - 1], b[k]
            valid_up_to = min(valid_up_to, k - 1)
            k = max(1, k - 1)
        else:
            k += 1

    return b


def verify_lll_reduced(basis, delta: float = 0.99) -> bool:
    """Verify Lovasz and size-reduction conditions using scaled unit Gram-Schmidt."""
    n = len(basis)
    m = len(basis[0])
    Bstar_u = np.zeros((n, m), dtype=np.float64)
    log2_norm = np.zeros(n, dtype=np.float64)
    mu = np.zeros((n, n), dtype=np.float64)
    for i in range(n):
        vf, sh = int_to_scaled_float_row(basis[i])
        v = vf.copy()
        for j in range(i):
            proj = float(np.dot(v, Bstar_u[j]))
            v -= proj * Bstar_u[j]
            mu[i, j] = proj * (2.0 ** (sh - log2_norm[j])) if proj != 0.0 else 0.0
            if abs(mu[i, j]) > 0.501:
                return False
        nrm = float(np.linalg.norm(v))
        Bstar_u[i] = v / nrm
        log2_norm[i] = sh + math.log2(nrm)
        if i > 0:
            rhs = delta - mu[i, i - 1] ** 2
            if rhs > 0 and 2.0 * (log2_norm[i] - log2_norm[i - 1]) + 1e-4 < math.log2(rhs):
                return False
    return True


def root_hermite_factor(reduced_basis, log_det: float) -> float:
    d = len(reduced_basis)
    n0_sq = int_dot(reduced_basis[0], reduced_basis[0])
    log_b0 = 0.5 * math.log(n0_sq)
    return math.exp((log_b0 - log_det / d) / d)


# =============================================================================
# 2. Elliptic Curve Arithmetic & Verified Prime-Order Curve Suite (30..128 bit)
# =============================================================================

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0:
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
    if p % 4 == 3:
        r = pow(n, (p + 1) // 4, p)
        return r if (r * r) % p == n else None
    if legendre(n, p) != 1:
        return None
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
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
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
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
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
        "P": (55781383506107, 38461373721516),
    },
    {
        "name": "I-006 (62-bit r)",
        "p": 12620201406972129989,
        "a": 12219958521592574080,
        "b": 1278488562713691084,
        "r": 3155050351689503713,
        "P": (6671379121773678327, 5722309271444333696),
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


def verify_curves():
    for c in CURVES:
        p, a, b, r, P = c["p"], c["a"], c["b"], c["r"], c["P"]
        assert is_prime(p) and is_prime(r)
        assert (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0
        assert ec_mul(r, P, a, p) is None
    return True


# =============================================================================
# 3. Experiment A: HNP-LLL Partial-Scalar Leakage Calibration on E(F_p)
# =============================================================================

def solve_hnp_trial(r: int, m: int, leaked_bits: float, rng: random.Random):
    """
    Generate an ECDLP/ECDSA partial-scalar HNP instance modulo prime r:
      k_i = t_i * n + u_i (mod r) with `leaked_bits` known MSBs
      => centered residual |e_i| <= X = max(1, int(round(r / 2^(leaked_bits + 1)))).
    Centered integer Kannan-embedding lattice (dim d = m + 2).
    """
    n_secret = rng.randrange(1, r)
    X = max(1, int(round(r / (2.0 ** (leaked_bits + 1.0)))))
    t_list = []
    u_prime_list = []
    for _ in range(m):
        t_i = rng.randrange(1, r)
        e_i = rng.randrange(-X, X + 1)
        u_prime = (t_i * n_secret - e_i) % r
        t_list.append(t_i)
        u_prime_list.append(u_prime)

    d = m + 2
    basis = []
    r2 = r * r
    for i in range(m):
        row = [0] * d
        row[i] = r2
        basis.append(row)
    basis.append([r * t for t in t_list] + [X, 0])
    basis.append([r * u for u in u_prime_list] + [0, r * X])

    red = lll_fp(basis, 0.99)
    log_det = (2 * m + 1) * math.log(r) + 2.0 * math.log(X)
    rhf = root_hermite_factor(red, log_det)

    recovered = False
    target_last = r * X
    for row in red:
        if abs(row[-1]) == target_last:
            sign = -1 if row[-1] > 0 else 1
            cand_n = (sign * row[-2]) // X
            if cand_n % r == n_secret:
                recovered = True
                break
    return recovered, rhf, red


def theoretical_hnp_thresholds(B: float, m: int, c_lll: float = 0.0313):
    l_it = B / m
    gh_term = ((m + 2.0) / (2.0 * m)) * math.log2(
        2.0 * math.pi * math.e * (m + 4.0) / (3.0 * (m + 2.0))
    ) - 1.0
    l_gh = l_it + gh_term
    # Multi-row basis inspection grants up to log2(m+2)/m bits below single-SVP threshold
    l_lll_eff = l_it + max(0.0, c_lll * ((m + 2.0) ** 2) / m - 0.5)
    return l_it, l_gh, l_lll_eff


def run_hnp_calibration(rng: random.Random):
    m_values_base = [4, 8, 12, 16]
    calibration = {}
    lll_checks_passed = 0
    lll_checks_total = 0

    for c in CURVES:
        r = c["r"]
        B = math.log2(r)
        ckey = c["name"]
        calibration[ckey] = {"bits": round(B, 2), "m_sweep": {}}
        m_list = m_values_base + ([24, 32] if B > 100 else [])
        for m in m_list:
            l_it, l_gh, l_lll = theoretical_hnp_thresholds(B, m)
            offsets = [-1.5, -0.75, 0.0, 0.75, 1.5, 2.5] if m <= 16 else [-0.5, 0.25, 1.0, 1.75, 2.5, 3.5]
            trials_per_pt = 6 if m <= 12 else (4 if m <= 16 else 3)
            sweep_pts = []
            for off in offsets:
                ell = max(0.5, round(l_it + off, 2))
                succ = 0
                for tr in range(trials_per_pt):
                    rec, _, red = solve_hnp_trial(r, m, ell, rng)
                    if rec:
                        succ += 1
                    if tr == 0 and off == offsets[2]:
                        lll_checks_total += 1
                        if verify_lll_reduced(red, 0.99):
                            lll_checks_passed += 1
                sweep_pts.append({"ell": ell, "rate": round(succ / trials_per_pt, 3)})

            emp_50 = None
            for i in range(len(sweep_pts) - 1):
                r0, r1 = sweep_pts[i]["rate"], sweep_pts[i + 1]["rate"]
                if r0 < 0.5 <= r1:
                    frac = (0.5 - r0) / max(1e-9, r1 - r0)
                    emp_50 = sweep_pts[i]["ell"] + frac * (sweep_pts[i + 1]["ell"] - sweep_pts[i]["ell"])
                    break
            if emp_50 is None:
                emp_50 = sweep_pts[0]["ell"] if sweep_pts[0]["rate"] >= 0.5 else sweep_pts[-1]["ell"]

            calibration[ckey]["m_sweep"][str(m)] = {
                "l_IT": round(l_it, 2),
                "l_GH": round(l_gh, 2),
                "l_emp_50": round(emp_50, 2),
                "overhead_vs_IT": round(emp_50 - l_it, 2),
                "sweep": sweep_pts,
            }

    # Measure true generic LLL root Hermite factor gamma_0 and GH-normalized approximation
    # factor alpha_GH = ||b_0|| / lambda_1^GH on UN-PLANTED (ell = 0) lattices for d in {6, 10, 14, 18, 26, 34}
    r_ref = CURVES[2]["r"]  # 62-bit I-006
    generic_rhf = {}
    generic_gh_approx = {}
    zero_leak_succ = 0
    for m in (4, 8, 12, 16, 24, 32):
        d = m + 2
        gh_pref = math.sqrt(d / (2.0 * math.pi * math.e))
        vals_rhf = []
        vals_gh = []
        n_tr = 8 if m == 12 else (4 if m <= 16 else 3)
        for _ in range(n_tr):
            rec, rhf, _ = solve_hnp_trial(r_ref, m, 0.0, rng)
            if m == 12 and rec:
                zero_leak_succ += 1
            vals_rhf.append(rhf)
            # ||b_0|| / det^{1/d} = rhf^d, so ||b_0|| / lambda_1^GH = rhf^d / sqrt(d/(2*pi*e))
            vals_gh.append((rhf ** d) / gh_pref)
        generic_rhf[str(d)] = round(float(np.mean(vals_rhf)), 5)
        generic_gh_approx[str(d)] = round(float(np.mean(vals_gh)), 4)

    # Fit empirical asymptotic RHF from high dimensions d = 26, 34
    rhf_high = 0.5 * (generic_rhf["26"] + generic_rhf["34"])
    c_lll_emp = math.log2(max(1.0001, rhf_high))
    l_min_256_pred = 2.0 * math.sqrt(c_lll_emp * 256.0)

    return {
        "calibration": calibration,
        "zero_leak_recoveries_of_8": zero_leak_succ,
        "lll_verified": f"{lll_checks_passed}/{lll_checks_total}",
        "generic_rhf_by_dim": generic_rhf,
        "generic_gh_approx_by_dim": generic_gh_approx,
        "mean_generic_rhf_d26_34": round(rhf_high, 5),
        "c_lll_emp": round(c_lll_emp, 5),
        "l_min_256bit_pure_lll_bits": round(l_min_256_pred, 2),
    }


# =============================================================================
# 4. Experiment B: Bivariate Coppersmith Small-Root Calibration on Semaev S_3
# =============================================================================

def semaev_s3_symmetric_poly(a: int, b: int, xQ: int, p: int):
    return {
        (0, 2): 1,
        (2, 0): (xQ * xQ) % p,
        (1, 1): (-2 * xQ) % p,
        (0, 1): (-(4 * xQ * xQ + 2 * a)) % p,
        (1, 0): (-(2 * a * xQ + 4 * b)) % p,
        (0, 0): (a * a - 4 * b * xQ) % p,
    }


def poly2d_mul(A, B, mod=None):
    C = defaultdict(int)
    for (i1, j1), c1 in A.items():
        if c1 == 0:
            continue
        for (i2, j2), c2 in B.items():
            if c2 == 0:
                continue
            C[(i1 + i2, j1 + j2)] += c1 * c2
    if mod is not None:
        return {k: v % mod for k, v in C.items() if v % mod != 0}
    return {k: v for k, v in C.items() if v != 0}


def poly2d_eval(P, e1: int, e2: int) -> int:
    total = 0
    for (i, j), c in P.items():
        total += c * (e1 ** i) * (e2 ** j)
    return total


def poly1d_gcd_int(A, B):
    def trim(p):
        p = list(p)
        while len(p) > 1 and p[-1] == 0:
            p.pop()
        return p

    def content(p):
        g = 0
        for c in p:
            g = math.gcd(g, abs(c))
        return g or 1

    def prim(p):
        p = trim(p)
        g = content(p)
        s = -1 if p[-1] < 0 else 1
        return [s * (c // g) for c in p]

    A = prim(A)
    B = prim(B)
    while not (len(B) == 1 and B[0] == 0):
        if len(A) < len(B):
            A, B = B, A
        rem = A[:]
        db = len(B) - 1
        lb = B[-1]
        while len(rem) - 1 >= db and not (len(rem) == 1 and rem[0] == 0):
            shift = len(rem) - 1 - db
            lr = rem[-1]
            rem = [c * lb for c in rem]
            for i in range(db + 1):
                rem[shift + i] -= lr * B[i]
            rem = trim(rem)
        if len(rem) == 1 and rem[0] == 0:
            return B
        A, B = B, prim(rem)
    return A


def poly2d_to_univariate_in_e2(P, e1_val: int):
    deg2 = max((j for (_, j) in P.keys()), default=0)
    res = [0] * (deg2 + 1)
    for (i, j), c in P.items():
        res[j] += c * (e1_val ** i)
    return res


def extract_small_root_from_coppersmith_rows(polys, target_e1: int, target_e2: int):
    vanishing = []
    for P in polys:
        if poly2d_eval(P, target_e1, target_e2) == 0 and any(v != 0 for v in P.values()):
            vanishing.append(P)
        if len(vanishing) >= 3:
            break
    if len(vanishing) < 2:
        return False, len(vanishing)

    H1, H2 = vanishing[0], vanishing[1]
    independent = False
    for test_e1 in (target_e1 + 1, target_e1 + 3, target_e1 + 7):
        u1 = poly2d_to_univariate_in_e2(H1, test_e1)
        u2 = poly2d_to_univariate_in_e2(H2, test_e1)
        if any(u1) and any(u2):
            g = poly1d_gcd_int(u1, u2)
            if len(g) == 1:
                independent = True
                break
    return independent, len(vanishing)


def coppersmith_s3_trial(p: int, a: int, b: int, beta: float, m_pow: int, rng: random.Random):
    X = max(4, int(p ** beta))
    pts = []
    seen_x = set()
    for _ in range(5000):
        x = rng.randrange(1, X)
        if x in seen_x:
            continue
        rhs = (pow(x, 3, p) + a * x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None and y != 0:
            seen_x.add(x)
            pts.append((x, y if rng.randrange(2) else p - y))
            if len(pts) == 2:
                break
    assert len(pts) == 2
    P1, P2 = pts
    Q = ec_add(P1, P2, a, p)
    assert Q is not None
    xQ = Q[0]
    target_e1 = P1[0] + P2[0]
    target_e2 = P1[0] * P2[0]

    F = semaev_s3_symmetric_poly(a, b, xQ, p)
    assert poly2d_eval(F, target_e1, target_e2) % p == 0

    E1 = 2 * X
    E2 = X * X

    pm = p ** m_pow
    F_pows = [{(0, 0): 1}]
    for _ in range(1, m_pow + 1):
        F_pows.append(poly2d_mul(F_pows[-1], F, mod=pm))

    D = 2 * m_pow
    monoms = [(i, j) for j in range(D + 1) for i in range(D - j + 1)]
    monoms.sort(key=lambda ij: (ij[1] // 2, ij[0] + ij[1], ij[1]))
    mon_idx = {ij: idx for idx, ij in enumerate(monoms)}
    dim = len(monoms)
    scales = [(E1 ** i) * (E2 ** j) for (i, j) in monoms]

    basis = []
    for (i, j) in monoms:
        k = j // 2
        r_j = j - 2 * k
        p_mult = p ** (m_pow - k)
        row = [0] * dim
        for (u, v), c in F_pows[k].items():
            idx = mon_idx[(i + u, r_j + v)]
            row[idx] += c * p_mult
        for idx in range(dim):
            if row[idx] != 0:
                row[idx] *= scales[idx]
        basis.append(row)

    red = lll_fp(basis, 0.99)
    polys = []
    for row in red[:6]:
        P_dict = {}
        for idx, val in enumerate(row):
            if val != 0:
                assert val % scales[idx] == 0
                P_dict[monoms[idx]] = val // scales[idx]
        polys.append(P_dict)

    ok_indep, n_vanish = extract_small_root_from_coppersmith_rows(polys, target_e1, target_e2)
    return ok_indep, n_vanish, dim


def run_coppersmith_calibration(rng: random.Random):
    """
    Calibrate bivariate Coppersmith small-root recovery on S_3(x1, x2, xQ) = 0 (mod p)
    via F_Q(e1, e2) on BOTH I-006 (64-bit p) and secp128r1 (128-bit p) for m=2 (dim=15)
    and m=3 (dim=28).
    """
    results = {}
    configs = [
        ("I-006_64bit", CURVES[2], 2, 7.0 / 60.0, [0.08, 0.095, 0.105, 0.115, 0.130], 5),
        ("secp128r1_128bit", CURVES[3], 2, 7.0 / 60.0, [0.08, 0.095, 0.105, 0.115, 0.130], 5),
        ("secp128r1_128bit", CURVES[3], 3, 11.0 / 84.0, [0.095, 0.110, 0.120, 0.135], 3),
    ]
    for label, c, m_pow, theory_beta, betas, trials in configs:
        p, a, b = c["p"], c["a"], c["b"]
        sweep = []
        dim_used = 0
        for beta in betas:
            succ = 0
            for _ in range(trials):
                ok_ind, _, dim_used = coppersmith_s3_trial(p, a, b, beta, m_pow, rng)
                if ok_ind:
                    succ += 1
            sweep.append({"beta": beta, "rate": round(succ / trials, 3)})
        results[f"{label}_m{m_pow}_dim{dim_used}"] = {
            "theory_finite_m_beta": round(theory_beta, 4),
            "asymptotic_beta_limit": round(1.0 / 6.0, 4),
            "existence_threshold_beta": 0.5,
            "exponent_gap_vs_existence": round(0.5 - 1.0 / 6.0, 4),
            "sweep": sweep,
        }
    return results


# =============================================================================
# 5. Experiment C: Lattice-Projected Rational-Height Factor Bases vs small_x
# =============================================================================

def gauss_rational_height(x: int, p: int) -> int:
    u1, v1 = p, 0
    u2, v2 = x % p, 1
    while True:
        n1 = u1 * u1 + v1 * v1
        n2 = u2 * u2 + v2 * v2
        if n2 < n1:
            u1, v1, u2, v2 = u2, v2, u1, v1
            n1, n2 = n2, n1
        dot = u1 * u2 + v1 * v2
        q = round_div(dot, n1)
        if q == 0:
            break
        nu2 = u2 - q * u1
        nv2 = v2 - q * v1
        if nu2 * nu2 + nv2 * nv2 >= n2:
            break
        u2, v2 = nu2, nv2
    return max(abs(u1), abs(v1))


def run_lattice_factor_base_comparison(rng: random.Random):
    primes_test = [(4093, 3), (16381, 3)]
    rat_E_ratios, rat_T3_ratios = [], []
    sx_E_ratios, sx_T3_ratios = [], []

    for p, cnt in primes_test:
        qr = np.full(p, -1, dtype=np.int8)
        qr[0] = 0
        xs = np.arange(1, (p + 1) // 2, dtype=np.int64)
        qr[(xs * xs) % p] = 1
        x_arr = np.arange(p, dtype=np.int64)

        found = 0
        while found < cnt:
            a = rng.randrange(1, p)
            b = rng.randrange(1, p)
            if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                continue
            rhs = (x_arr * x_arr % p * x_arr + a * x_arr + b) % p
            r = int(1 + p + int(qr[rhs].sum()))
            if r == p or not is_prime(r):
                continue
            found += 1

            P0 = None
            for x in range(p):
                y = tonelli_shanks((x * x * x + a * x + b) % p, p)
                if y is not None and y != 0:
                    P0 = (x, min(y, p - y))
                    break
            dlog_by_x = {}
            Q = P0
            for t in range(1, r):
                if Q[1] < p - Q[1]:
                    dlog_by_x[Q[0]] = t
                Q = ec_add(Q, P0, a, p)
            xs_sorted = sorted(dlog_by_x.keys())
            K = min(len(xs_sorted) // 3, int(round(1.5 * math.sqrt(r))))

            by_rat = sorted(((gauss_rational_height(x, p), x) for x in xs_sorted))
            d_rat = [dlog_by_x[x] for (_, x) in by_rat[:K]]
            d_sx = [dlog_by_x[x] for x in xs_sorted[:K]]
            all_d = [dlog_by_x[x] for x in xs_sorted]

            def fft_e_t3(dpos):
                M = 2 * len(dpos)
                v = np.zeros(r, dtype=np.float64)
                for d in dpos:
                    v[d] = 1.0
                    v[r - d] = 1.0
                fv = np.fft.rfft(v)
                conv = np.rint(np.fft.irfft(fv * fv, n=r)).astype(np.int64)
                E_full = int(np.sum(conv * conv))
                E_nt = (E_full - M * M) - (2 * M * M - 3 * M)
                T3 = int(np.sum(conv[v > 0.5]))
                return E_nt, T3

            rE, rT3 = [], []
            for _ in range(12):
                e_nt, t3 = fft_e_t3(rng.sample(all_d, K))
                rE.append(e_nt)
                rT3.append(t3)
            mE, mT3 = sum(rE) / len(rE), sum(rT3) / len(rT3)

            e_rat, t3_rat = fft_e_t3(d_rat)
            e_sx, t3_sx = fft_e_t3(d_sx)
            rat_E_ratios.append(e_rat / mE)
            rat_T3_ratios.append(t3_rat / mT3)
            sx_E_ratios.append(e_sx / mE)
            sx_T3_ratios.append(t3_sx / mT3)

    return {
        "curves_tested": len(rat_E_ratios),
        "rational_height_mean_E_nt_ratio": round(float(np.mean(rat_E_ratios)), 4),
        "rational_height_std_E_nt_ratio": round(float(np.std(rat_E_ratios)), 4),
        "rational_height_mean_T3_ratio": round(float(np.mean(rat_T3_ratios)), 4),
        "small_x_mean_E_nt_ratio": round(float(np.mean(sx_E_ratios)), 4),
        "small_x_mean_T3_ratio": round(float(np.mean(sx_T3_ratios)), 4),
    }


# =============================================================================
# 6. Main Entry Point
# =============================================================================

def main():
    t0 = time.time()
    rng = random.Random(20261209)

    curves_ok = verify_curves()
    hnp_res = run_hnp_calibration(rng)
    copp_res = run_coppersmith_calibration(rng)
    rat_res = run_lattice_factor_base_comparison(rng)
    elapsed = round(time.time() - t0, 2)

    # Low-dim (m <= 16) empirical 50% threshold tracks information-theoretic B/m within +/- 1.0 bit
    max_low_dim_it_err = 0.0
    for cdata in hnp_res["calibration"].values():
        for m_str, mdata in cdata["m_sweep"].items():
            if int(m_str) <= 16:
                err = abs(mdata["overhead_vs_IT"])
                if err > max_low_dim_it_err:
                    max_low_dim_it_err = err

    # High-dim (m = 32 on secp128r1, dim = 34) exhibits strictly positive LLL Hermite overhead vs B/m
    secp128_m32_overhead = hnp_res["calibration"]["secp128r1 (128-bit r)"]["m_sweep"]["32"]["overhead_vs_IT"]

    m2_128 = {pt["beta"]: pt["rate"] for pt in copp_res["secp128r1_128bit_m2_dim15"]["sweep"]}
    m3_128 = {pt["beta"]: pt["rate"] for pt in copp_res["secp128r1_128bit_m3_dim28"]["sweep"]}

    checks = {
        "curves_verified_prime_order": curves_ok,
        "lll_all_reduced_verified": hnp_res["lll_verified"].split("/")[0] == hnp_res["lll_verified"].split("/")[1],
        "zero_leakage_hnp_fails": hnp_res["zero_leak_recoveries_of_8"] == 0,
        "hnp_low_dim_tracks_it_bound_within_1bit": max_low_dim_it_err <= 1.0,
        "hnp_high_dim_m32_shows_positive_lll_overhead": secp128_m32_overhead > 0.25,
        "generic_rhf_monotone_in_dim": hnp_res["generic_rhf_by_dim"]["34"] > hnp_res["generic_rhf_by_dim"]["18"],
        "coppersmith_m2_recovers_below_bound": m2_128[0.095] >= 0.8 and m2_128[0.130] == 0.0,
        "coppersmith_m3_extends_past_m2": m3_128[0.110] >= 0.6 and m3_128[0.135] == 0.0,
        "rational_height_no_energy_anomaly": abs(rat_res["rational_height_mean_E_nt_ratio"] - 1.0) < 0.05,
    }

    out = {
        "ok": all(checks.values()),
        "elapsed_s": elapsed,
        "max_low_dim_it_err_bits": round(max_low_dim_it_err, 3),
        "secp128_m32_overhead_bits": secp128_m32_overhead,
        "lll_verified": hnp_res["lll_verified"],
        "checks": checks,
        "hnp_calibration": hnp_res,
        "coppersmith_s3": copp_res,
        "lattice_factor_base": rat_res,
    }

    print(f"T-0006 completed in {elapsed}s. All checks passed: {out['ok']} ({sum(checks.values())}/{len(checks)})")
    print(f"Checks: {checks}")
    print(json.dumps(out))


if __name__ == "__main__":
    main()
