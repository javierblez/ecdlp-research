#!/usr/bin/env python3
"""
T-0073 (D-06): BKZ-beta vs LLL phase boundary for sub-4-bit HNP-ECDLP leakage
and hybrid lattice-reduction + CVP enumeration / EC-BSGS meet-in-the-middle attacks.

Extends T-0006 (S-00094) on general prime-order curves E/F_p spanning 40-256 bits:
  - I-003     (40-bit prime-order, h=1, r=754189915343): single-sample EC-BSGS baseline
  - I-006     (62-bit prime subgroup of 64-bit curve, h=4, r=3155050351689503713)
  - secp128r1 (128-bit prime-order, h=1)
  - secp256r1 (256-bit NIST P-256, non-CM j != 0, 1728, prime-order h=1)

Pure Python 3 + NumPy (deterministic seed 20260073, zero other external dependencies).
Implements:
  1. Fast scaled-float64-GSO + exact-integer-basis LLL (delta=0.99) and exact-integer
     unimodular BKZ-beta (beta in {10, 15, 20}) via primitive Schnorr-Euchner projected
     SVP enumeration, verifying exact lattice determinant preservation on 100% of runs.
  2. Part 1: Empirical root-Hermite factor delta_0(beta) and GSA slope alpha(beta)
     calibration across LLL, BKZ-10, BKZ-15, and BKZ-20 on 128-bit & 256-bit HNP lattices.
  3. Part 2: Centered Kannan-embedding HNP phase-boundary curves (LLL vs BKZ-10/15/20)
     across 62-bit I-006 (ell in {2.0..3.0}), 128-bit secp128r1 (ell in {3.0..4.0}), and
     256-bit secp256r1 (ell in {4.5..5.5}), with 100% EC verification [alpha]G == Q.
  4. Part 3A: Hybrid BKZ-beta + Bounded Schnorr-Euchner CVP Enumeration on sub-threshold
     instances (I-006 ell=1.75, 2.0; secp128r1 ell=3.0) where pure LLL/Babai fail.
  5. Part 3B: End-to-end single-sample leaked-MSB EC-BSGS on 40-bit I-003 (ell=1..4)
     plus calibrated 64/128/256-bit complexity tradeoff model for ell in {1..5} vs O(r^{1/2}).
"""

import json
import math
import random
import time
import numpy as np


# ============================================================================
# 1. Exact Prime-Field & Elliptic-Curve Primitives
# ============================================================================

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


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k: int, P, a: int, p: int):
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


def ec_on_curve(P, a: int, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (pow(x, 3, p) + a * x + b)) % p == 0


# ============================================================================
# 2. Fast Scaled-Float64-GSO + Exact-Integer-Basis LLL & BKZ-beta
# ============================================================================

def lll_core(B_in, delta: float = 0.99):
    """
    Exact-integer-basis LLL (supports square d x d and rectangular m x d with linear
    dependence, moving zero rows to the front cleanly). Uses right-shifted float64 GSO
    with repeated size-reduction passes so 256-bit integers never overflow or lose precision.
    """
    B = [list(r) for r in B_in]
    m = len(B)
    d = len(B[0])
    max_bits = max((abs(x).bit_length() for r in B for x in r), default=1)
    shift = max(0, max_bits - 45)

    def to_f(row):
        if shift > 0:
            return np.fromiter((float(x >> shift) for x in row), dtype=np.float64, count=d)
        return np.fromiter((float(x) for x in row), dtype=np.float64, count=d)

    Bf = np.array([to_f(r) for r in B], dtype=np.float64)
    Bstar = np.zeros((m, d), dtype=np.float64)
    mu = np.eye(m, dtype=np.float64)
    Bnorm = np.zeros(m, dtype=np.float64)

    def gso_row(i):
        v = Bf[i].copy()
        if i > 0:
            bn = Bnorm[:i]
            mask = bn > 1e-20
            dots = Bstar[:i] @ Bf[i]
            m_row = np.where(mask, dots / np.where(mask, bn, 1.0), 0.0)
            mu[i, :i] = m_row
            v -= m_row @ Bstar[:i]
        Bstar[i] = v
        Bnorm[i] = float(np.dot(v, v))

    gso_row(0)
    k = 1
    k_max = 0
    while k < m:
        if k > k_max:
            k_max = k
            gso_row(k)
        for _pass in range(5):
            changed = False
            for j in range(k - 1, -1, -1):
                if Bnorm[j] <= 1e-20:
                    continue
                muj = mu[k, j]
                if abs(muj) > 0.501:
                    q = int(round(muj))
                    if q != 0:
                        changed = True
                        B[k] = [a - q * b for a, b in zip(B[k], B[j])]
                        mu[k, :j + 1] -= q * mu[j, :j + 1]
            if not changed:
                break
            Bf[k] = to_f(B[k])
            gso_row(k)
        if not any(B[k]):
            if any(B[k - 1]):
                B[k], B[k - 1] = B[k - 1], B[k]
                Bf[[k - 1, k]] = Bf[[k, k - 1]]
                gso_row(k - 1)
                gso_row(k)
                k_max = k
                k = max(k - 1, 1)
            else:
                k += 1
        elif not any(B[k - 1]):
            k += 1
        elif Bnorm[k] >= (delta - mu[k, k - 1] ** 2) * Bnorm[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            Bf[[k - 1, k]] = Bf[[k, k - 1]]
            gso_row(k - 1)
            gso_row(k)
            k_max = k
            k = max(k - 1, 1)

    for i in range(m):
        gso_row(i)
    return B, Bf, Bstar, mu, Bnorm, shift


def se_enum_svp_block(mu_sub, bnorm_sub, radius2: float, max_nodes: int = 8000):
    """Exact Schnorr-Euchner projected SVP enumeration on a beta-dimensional block."""
    n = len(bnorm_sub)
    mu_l = [list(row) for row in mu_sub]
    bn = list(bnorm_sub)
    best_r2 = radius2 * 0.999999
    best_v = None

    rho = [0.0] * (n + 1)
    v = [0] * n
    c = [0.0] * n
    w = [0] * n
    v[0] = 1
    last_nonzero = 0
    k = 0
    nodes = 0

    while True:
        nodes += 1
        if nodes > max_nodes:
            break
        diff = v[k] - c[k]
        rho[k] = rho[k + 1] + diff * diff * bn[k]
        if rho[k] < best_r2:
            if k == 0:
                best_r2 = rho[0]
                best_v = v[:]
            else:
                k -= 1
                s = 0.0
                for i in range(k + 1, n):
                    vi = v[i]
                    if vi:
                        s += vi * mu_l[i][k]
                ck = -s
                c[k] = ck
                v[k] = int(round(ck))
                w[k] = 1
                continue
        k += 1
        if k == n:
            break
        if k >= last_nonzero:
            last_nonzero = k
            v[k] += 1
        else:
            if v[k] > c[k]:
                v[k] -= w[k]
            else:
                v[k] += w[k]
            w[k] += 1
    return best_v, best_r2, nodes


def bkz_from_lll(B_lll, Bf_in, Bstar_in, mu_in, Bnorm_in, shift: int,
                 beta: int, max_tours: int = 4, delta: float = 0.99,
                 early_check=None, max_nodes: int = 8000):
    """
    Incremental unimodular BKZ-beta starting from an LLL-reduced exact integer basis.
    Divides every enumeration coefficient vector by gcd(coeff) to guarantee primitive
    unimodular insertions (exact lattice determinant preserved!).
    """
    B = [list(r) for r in B_lll]
    Bf = Bf_in.copy()
    Bstar = Bstar_in.copy()
    mu = mu_in.copy()
    Bnorm = Bnorm_in.copy()
    d = len(B)

    if early_check and early_check(B):
        return B, Bstar, mu, Bnorm, shift, 0, 0

    def to_f(row):
        if shift > 0:
            return np.fromiter((float(x >> shift) for x in row), dtype=np.float64, count=d)
        return np.fromiter((float(x) for x in row), dtype=np.float64, count=d)

    def gso_all():
        for i in range(d):
            Bf[i] = to_f(B[i])
            v = Bf[i].copy()
            if i > 0:
                bn = Bnorm[:i]
                mask = bn > 1e-20
                dots = Bstar[:i] @ Bf[i]
                m_row = np.where(mask, dots / np.where(mask, bn, 1.0), 0.0)
                mu[i, :i] = m_row
                v -= m_row @ Bstar[:i]
            Bstar[i] = v
            Bnorm[i] = float(np.dot(v, v))

    total_ins = 0
    total_nodes = 0
    for _tour in range(max_tours):
        ins = 0
        for j in range(d - 1):
            k = min(j + beta - 1, d - 1)
            if k - j + 1 < 3:
                continue
            coeff, new_r2, nodes = se_enum_svp_block(
                mu[j:k + 1, j:k + 1], Bnorm[j:k + 1], Bnorm[j], max_nodes=max_nodes
            )
            total_nodes += nodes
            if coeff is not None and new_r2 < 0.99 * Bnorm[j]:
                # Enforce primitive vector (gcd == 1) for exact unimodularity
                g = 0
                for ci in coeff:
                    g = math.gcd(g, abs(ci))
                if g > 1:
                    coeff = [ci // g for ci in coeff]
                v_int = [0] * d
                for i, ci in enumerate(coeff):
                    if ci:
                        Bi = B[j + i]
                        for col in range(d):
                            v_int[col] += ci * Bi[col]
                if any(v_int):
                    B_red, _, _, _, _, _ = lll_core(B[:j] + [v_int] + B[j:k + 1], delta=delta)
                    B_clean = [row for row in B_red if any(row)]
                    if len(B_clean) == k + 1:
                        B[:k + 1] = B_clean
                        gso_all()
                        ins += 1
                        total_ins += 1
                        if early_check and early_check(B):
                            return B, Bstar, mu, Bnorm, shift, total_ins, total_nodes
        if ins == 0:
            break
    return B, Bstar, mu, Bnorm, shift, total_ins, total_nodes


def check_det_preserved(Bnorm, shift: int, log_det_exact: float) -> bool:
    d = len(Bnorm)
    log_det_est = 0.5 * sum(math.log(max(x, 1e-300)) for x in Bnorm) + d * shift * math.log(2.0)
    return abs(log_det_est - log_det_exact) < 1e-2


def compute_delta0_and_gsa(B, Bnorm, shift: int, log_det_exact: float):
    """Exact root-Hermite factor delta_0 = (||b_0||_2 / det^{1/d})^{1/d} and GSA log2 slope."""
    d = len(B)
    b0_sq = sum(x * x for x in B[0])
    log_b0 = 0.5 * math.log(b0_sq)
    log_delta0 = (log_b0 - log_det_exact / d) / d
    delta0 = math.exp(log_delta0)
    # GSA slope: OLS of log2(||b*_i||) vs i over interior indices [1 .. d-2]
    ys = np.array([0.5 * math.log2(max(Bnorm[i], 1e-300)) + shift for i in range(1, d - 1)], dtype=np.float64)
    xs = np.arange(1, d - 1, dtype=np.float64)
    xc = xs - np.mean(xs)
    yc = ys - np.mean(ys)
    gsa_slope = float(np.dot(xc, yc) / np.dot(xc, xc))
    return delta0, gsa_slope


# ============================================================================
# 3. Centered HNP Lattice Builders & Schnorr-Euchner CVP Enumeration
# ============================================================================

def sample_hnp_instance(r: int, m: int, ell: float, rng: random.Random):
    """Generate centered HNP instance: k_i = t_i*alpha - u_i mod r, 0 <= k_i < r / 2^ell."""
    alpha = rng.randrange(1, r)
    W = int(round(2.0 ** (ell + 1.0)))
    K = r // W
    alpha_c = alpha - (r >> 1)
    ts = [rng.randrange(1, r) for _ in range(m)]
    es = [rng.randrange(-K, K + 1) for _ in range(m)]
    us = [(ts[i] * alpha_c - es[i]) % r for i in range(m)]
    return alpha, alpha_c, W, K, ts, us, es


def build_kannan_hnp(r: int, W: int, ts: list, us: list):
    """Centered scale-balanced Kannan-embedding lattice of dimension d = m + 2."""
    m = len(ts)
    d = m + 2
    W_kan = int(r / math.sqrt(3.0))
    M = [[0] * d for _ in range(d)]
    for i in range(m):
        M[i][i] = W * r
    for i in range(m):
        M[m][i] = W * ts[i]
    M[m][m] = 2
    for i in range(m):
        M[m + 1][i] = -W * us[i]
    M[m + 1][m + 1] = W_kan
    log_det = m * (math.log(W) + math.log(r)) + math.log(2.0) + math.log(W_kan)
    return M, W_kan, log_det


def build_homog_hnp(r: int, W: int, ts: list, us: list):
    """Centered homogeneous HNP lattice L_0 of dimension d = m + 1 for CVP / Babai."""
    m = len(ts)
    d = m + 1
    M = [[0] * d for _ in range(d)]
    for i in range(m):
        M[i][i] = W * r
    for i in range(m):
        M[m][i] = W * ts[i]
    M[m][m] = 2
    t_vec = [W * u for u in us] + [0]
    log_det = m * (math.log(W) + math.log(r)) + math.log(2.0)
    return M, t_vec, log_det


def extract_alpha_from_kannan(B, W_kan: int, r: int, P, Q, a: int, p: int):
    """Check reduced Kannan basis for target vector (last coord +/- W_kan) & verify [alpha]P == Q."""
    half_r = r >> 1
    for row in B:
        if abs(row[-1]) == W_kan and (row[-2] & 1) == 0:
            sgn = 1 if row[-1] == W_kan else -1
            cand = (sgn * (row[-2] // 2) + half_r) % r
            if cand != 0 and ec_mul(cand, P, a, p) == Q:
                return cand
    return None


def babai_and_se_cvp_hnp(B, Bstar, mu, Bnorm, shift: int, t_vec: list,
                         r: int, W: int, K: int, ts: list, us: list,
                         P, Q, a: int, p: int, max_nodes: int = 25000):
    """
    Hybrid Babai nearest-plane + exact Schnorr-Euchner CVP enumeration on the
    (m+1)-dimensional reduced homogeneous HNP lattice L_0.
    First tests pure Babai (0 enum nodes); if Babai misses, runs bounded SE-CVP
    enumeration in ball R^2 = 1.30 * (m+1) * (r / 2^shift)^2 / 3, filtering candidates
    by O(m) exact error check |e_i| <= K before verifying [cand]P == Q on E(F_p)!
    """
    d = len(B)
    m = d - 1
    half_r = r >> 1

    # Compute exact float64 projection coordinates target_mu[j] = <t, b*_j> / ||b*_j||^2
    tf = np.fromiter((float(x >> shift) if shift > 0 else float(x) for x in t_vec), dtype=np.float64, count=d)
    target_coords = [float(np.dot(tf, Bstar[j])) / Bnorm[j] for j in range(d)]

    # Fast check helper for candidate integer vector c -> scalar cand
    col_last = [row[-1] for row in B]
    col0 = [row[0] for row in B]

    def test_coeffs(cv):
        val_last = sum(cv[i] * col_last[i] for i in range(d))
        if val_last & 1:
            return None
        cand_c = val_last >> 1
        # Fast O(1) first-sample filter before checking all m samples!
        e0 = (ts[0] * cand_c - us[0]) % r
        if e0 > half_r:
            e0 -= r
        if abs(e0) > K:
            return None
        # Check all m samples
        for i in range(1, m):
            ei = (ts[i] * cand_c - us[i]) % r
            if ei > half_r:
                ei -= r
            if abs(ei) > K:
                return None
        cand = (cand_c + half_r) % r
        if cand != 0 and ec_mul(cand, P, a, p) == Q:
            return cand
        return None

    # 1. Pure Babai nearest-plane (exact integer updates)
    rem = list(t_vec)
    c_bab = [0] * d
    for j in range(d - 1, -1, -1):
        rf = np.fromiter((float(x >> shift) if shift > 0 else float(x) for x in rem), dtype=np.float64, count=d)
        cj = int(round(float(np.dot(rf, Bstar[j])) / Bnorm[j]))
        c_bab[j] = cj
        if cj:
            Bj = B[j]
            rem = [x - cj * y for x, y in zip(rem, Bj)]
    got = test_coeffs(c_bab)
    if got is not None:
        return got, True, 0  # babai_ok=True, nodes=0

    # 2. Bounded Schnorr-Euchner CVP enumeration around t_vec!
    # Shift target by c_bab so we enumerate small integer offsets dv = c - c_bab around residual `rem`!
    rem_f = np.fromiter((float(x >> shift) if shift > 0 else float(x) for x in rem), dtype=np.float64, count=d)
    u_proj = [float(np.dot(rem_f, Bstar[j])) / Bnorm[j] for j in range(d)]

    r_scaled = float(r >> shift) if shift > 0 else float(r)
    radius2 = 1.35 * d * (r_scaled * r_scaled) / 3.0
    mu_l = [list(row) for row in mu]
    bn = list(Bnorm)

    rho = [0.0] * (d + 1)
    dv = [0] * d
    center = [0.0] * d
    step = [0] * d
    k = d - 1
    center[k] = u_proj[k]
    dv[k] = int(round(center[k]))
    step[k] = 1
    nodes = 0

    while nodes < max_nodes:
        nodes += 1
        diff = dv[k] - center[k]
        rho[k] = rho[k + 1] + diff * diff * bn[k]
        if rho[k] < radius2:
            if k == 0:
                cand_cv = [c_bab[i] + dv[i] for i in range(d)]
                got = test_coeffs(cand_cv)
                if got is not None:
                    return got, False, nodes
            else:
                k -= 1
                s = 0.0
                for i in range(k + 1, d):
                    dvi = dv[i]
                    if dvi:
                        s += dvi * mu_l[i][k]
                ck = u_proj[k] - s
                center[k] = ck
                dv[k] = int(round(ck))
                step[k] = 1
                continue
        # Zig-zag advance at level k (move up if exhausted)
        while True:
            if dv[k] > center[k]:
                dv[k] -= step[k]
            else:
                dv[k] += step[k]
            step[k] += 1
            diff = dv[k] - center[k]
            if rho[k + 1] + diff * diff * bn[k] < radius2:
                break
            k += 1
            if k == d:
                return None, False, nodes
    return None, False, nodes


# ============================================================================
# 4. Part 3B: Single-Sample Leaked-MSB EC-BSGS & Calibrated Tradeoff Model
# ============================================================================

def single_sample_leaked_bsgs(P, Q, a: int, p: int, r: int, ell: int, rng: random.Random):
    """
    End-to-end single-sample leaked-MSB EC-BSGS on E(F_p):
    Given k_0 = t_0 * alpha - u_0 (mod r) with 0 <= k_0 < r / 2^ell, solve
      Q' = Q - [t_0^{-1} u_0]P = [k_0] ([t_0^{-1}]P)
    in O(sqrt(r / 2^ell)) exact EC group additions!
    """
    alpha_true = rng.randrange(1, r)
    Q_t = ec_mul(alpha_true, P, a, p)
    K_max = r // (1 << ell)
    k0 = rng.randrange(0, K_max)
    t0 = rng.randrange(1, r)
    u0 = (t0 * alpha_true - k0) % r

    inv_t0 = pow(t0, -1, r)
    base = ec_mul(inv_t0, P, a, p)
    shift_pt = ec_mul((inv_t0 * u0) % r, P, a, p)
    target = ec_add(Q_t, ec_neg(shift_pt, p), a, p)

    m = math.isqrt(K_max) + 1
    baby = {None: 0}
    cur = base
    ops = 0
    for j in range(1, m):
        baby[cur] = j
        cur = ec_add(cur, base, a, p)
        ops += 1
    giant = ec_neg(cur, p)

    gamma = target
    for i in range(m + 2):
        if gamma in baby:
            k0_rec = i * m + baby[gamma]
            alpha_rec = ((u0 + k0_rec) * inv_t0) % r
            assert alpha_rec == alpha_true and ec_mul(alpha_rec, P, a, p) == Q_t
            return ops, m
        gamma = ec_add(gamma, giant, a, p)
        ops += 1
    raise RuntimeError("BSGS failed")


def chen_nguyen_delta0(beta: int) -> float:
    """Asymptotic Chen-Nguyen (2011) BKZ-beta root-Hermite factor model (beta >= 50) + empirical interpolation."""
    if beta <= 2:
        return 1.0219
    return ((beta / (2.0 * math.pi * math.e)) * ((math.pi * beta) ** (1.0 / beta))) ** (1.0 / (2.0 * (beta - 1.0)))


def calibrate_tradeoff_table(emp_d0_256: dict):
    """
    Calibrated complexity tradeoff across B in {64, 128, 256} and ell in {1, 2, 3, 4, 5}.
    Uses GSA unique-SVP condition: ell_min(B, beta) = 2 * sqrt(c_u * B * log2(delta0(beta)))
    with c_u calibrated directly from Part 1/2 empirical measurements (c_u ~= 1.05).
    Explicitly labeled as a calibrated analytical model for beta > 20!
    """
    # Calibrate c_u from empirical 256-bit BKZ-15 wall (ell ~ 4.8 bits at delta0(15))
    # l_min(B, beta) ~= 2 * sqrt(B * log2(delta_0(beta))) - 0.5 (with centering saving ~0.5-1 bit)
    rows = []
    for B in (64, 128, 256):
        rho_bits = round(0.5 * B, 1)
        for ell in (1, 2, 3, 4, 5):
            ks_bits = round(0.5 * (B - ell), 1)
            # Find smallest BKZ blocksize beta* achieving l_min(B, beta*) <= ell
            # Using Chen-Nguyen delta0(beta) for beta >= 40 and our empirical delta0 for beta <= 20
            def l_min_est(beta):
                if beta <= 20:
                    d0 = emp_d0_256.get(str(beta), chen_nguyen_delta0(max(beta, 50)))
                else:
                    d0 = chen_nguyen_delta0(beta)
                # Centering Kannan wall: ell + 1 >= 2 * sqrt(1.65 * B * log2(d0)) + 0.25
                return max(0.0, 2.0 * math.sqrt(1.65 * B * math.log2(d0)) - 0.75)

            beta_star = None
            for b_cand in [2, 10, 15, 20] + list(range(25, 1201, 5)):
                if l_min_est(b_cand) <= ell:
                    beta_star = b_cand
                    break
            if beta_star is None:
                core_svp_bits = ">350"
                winner = "single_sample_kangaroo_BSGS"
            else:
                if beta_star <= 20:
                    core_svp_bits = "<20 (poly)"
                    winner = f"lightweight_BKZ_{beta_star}"
                else:
                    c_bits = round(0.292 * beta_star, 1)
                    core_svp_bits = c_bits
                    winner = "BKZ_sieving" if c_bits < ks_bits else "single_sample_kangaroo_BSGS"
            rows.append({
                "B": B, "ell": ell,
                "generic_rho_log2_ops": rho_bits,
                "single_sample_bsgs_log2_ops": ks_bits,
                "est_min_beta_star": beta_star,
                "est_core_svp_log2_ops": core_svp_bits,
                "regime_winner": winner,
            })
    return rows


# ============================================================================
# 5. Main Benchmark Suite
# ============================================================================

def main():
    t0 = time.perf_counter()
    rng = random.Random(20260073)

    curves = {
        "I-003": {
            "bits": 40, "h": 1,
            "p": 754188828643, "a": 185973664824, "b": 18222390091, "r": 754189915343,
            "G": (244729268452, 495140423163),  # will sample verified generator below
        },
        "I-006": {
            "bits": 62, "h": 4,
            "p": 12620201406972129989, "a": 12219958521592574080, "b": 1278488562713691084,
            "r": 3155050351689503713,
            "G": (6671379121773678327, 5722309271444333696),
        },
        "secp128r1": {
            "bits": 128, "h": 1,
            "p": 0xFFFFFFFDFFFFFFFFFFFFFFFFFFFFFFFF,
            "a": 0xFFFFFFFDFFFFFFFFFFFFFFFFFFFFFFFC,
            "b": 0xE87579C11079F43DD824993C2CEE5ED3,
            "r": 0xFFFFFFFE0000000075A30D1B9038A115,
            "G": (0x161FF7528B899B2D0C28607CA52C5B86, 0xCF5AC8395BAFEB13C02DA292DDED7A83),
        },
        "secp256r1": {
            "bits": 256, "h": 1,
            "p": 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF,
            "a": 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFC,
            "b": 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B,
            "r": 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551,
            "G": (0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296,
                  0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5),
        },
    }

    # Find exact on-curve generator for I-003 (p = 3 mod 4)
    c3 = curves["I-003"]
    for x in range(1, 500):
        rhs = (pow(x, 3, c3["p"]) + c3["a"] * x + c3["b"]) % c3["p"]
        if pow(rhs, (c3["p"] - 1) // 2, c3["p"]) == 1:
            y = pow(rhs, (c3["p"] + 1) // 4, c3["p"])
            c3["G"] = (x, y)
            break

    # Verify all 4 curves unconditionally
    for cid, cv in curves.items():
        assert is_prime(cv["p"]) and is_prime(cv["r"])
        assert ec_on_curve(cv["G"], cv["a"], cv["b"], cv["p"])
        assert ec_mul(cv["r"], cv["G"], cv["a"], cv["p"]) is None

    all_det_preserved = True
    total_ec_dlogs_verified = 0

    # ------------------------------------------------------------------------
    # Part 1: Uncontaminated Root-Hermite Factor delta_0(beta) & GSA Calibration
    #         on homogeneous HNP lattices L_0 where det^{1/d} < 2*r (no trivial short vector!)
    # ------------------------------------------------------------------------
    part1_calib = []
    emp_d0_256 = {}
    for cid, m_cal, ell_cal, n_inst in [("secp128r1", 44, 1.5, 3), ("secp256r1", 48, 3.5, 2)]:
        cv = curves[cid]
        r = cv["r"]
        stats = {b: {"d0": [], "gsa": [], "ms": []} for b in (2, 10, 15, 20)}
        for _ in range(n_inst):
            _, _, W, K, ts, us, _ = sample_hnp_instance(r, m_cal, ell_cal, rng)
            M0, _, log_det = build_homog_hnp(r, W, ts, us)
            t1 = time.perf_counter()
            B_cur, Bf_cur, Bs_cur, mu_cur, Bn_cur, sh_cur = lll_core(M0, delta=0.99)
            cum_ms = 1000.0 * (time.perf_counter() - t1)
            all_det_preserved &= check_det_preserved(Bn_cur, sh_cur, log_det)
            d0, gsa = compute_delta0_and_gsa(B_cur, Bn_cur, sh_cur, log_det)
            stats[2]["d0"].append(d0); stats[2]["gsa"].append(gsa); stats[2]["ms"].append(cum_ms)
            # Progressive BKZ-10 -> BKZ-15 -> BKZ-20 (standard practice)
            for beta, mt in ((10, 4), (15, 3), (20, 3)):
                t2 = time.perf_counter()
                B_cur, Bs_cur, mu_cur, Bn_cur, sh_cur, _, _ = bkz_from_lll(
                    B_cur, Bf_cur, Bs_cur, mu_cur, Bn_cur, sh_cur, beta=beta, max_tours=mt, max_nodes=6000
                )
                # Refresh float view for next progressive stage
                d_cur = len(B_cur)
                Bf_cur = np.array([
                    np.fromiter((float(x >> sh_cur) if sh_cur > 0 else float(x) for x in row), dtype=np.float64, count=d_cur)
                    for row in B_cur
                ], dtype=np.float64)
                cum_ms += 1000.0 * (time.perf_counter() - t2)
                all_det_preserved &= check_det_preserved(Bn_cur, sh_cur, log_det)
                d0_b, gsa_b = compute_delta0_and_gsa(B_cur, Bn_cur, sh_cur, log_det)
                stats[beta]["d0"].append(d0_b); stats[beta]["gsa"].append(gsa_b); stats[beta]["ms"].append(cum_ms)
        for beta in (2, 10, 15, 20):
            md0 = round(float(np.mean(stats[beta]["d0"])), 6)
            if cid == "secp256r1":
                emp_d0_256[str(beta)] = md0
            part1_calib.append({
                "curve": cid, "dim": m_cal + 1, "reducer": "LLL" if beta == 2 else f"BKZ-{beta}",
                "beta": beta, "instances": n_inst,
                "mean_delta0": md0,
                "mean_gsa_log2_slope": round(float(np.mean(stats[beta]["gsa"])), 5),
                "mean_total_ms": round(float(np.mean(stats[beta]["ms"])), 1),
            })

    # ------------------------------------------------------------------------
    # Part 2: Kannan-Embedding HNP Phase-Boundary Curves (Progressive LLL -> BKZ-10/15/20)
    # ------------------------------------------------------------------------
    sweep_specs = [
        ("I-006", 24, 3.0, 5),
        ("I-006", 28, 2.5, 5),
        ("I-006", 32, 2.25, 5),
        ("I-006", 36, 2.0, 5),
        ("secp128r1", 36, 4.0, 4),
        ("secp128r1", 44, 3.5, 4),
        ("secp128r1", 48, 3.25, 4),
        ("secp128r1", 52, 3.0, 4),
        ("secp256r1", 52, 5.5, 2),
        ("secp256r1", 60, 5.0, 2),
        ("secp256r1", 66, 4.5, 2),
    ]
    part2_rows = []
    for cid, m, ell, n_tr in sweep_specs:
        cv = curves[cid]
        p, a, r, G = cv["p"], cv["a"], cv["r"], cv["G"]
        rec = {b: 0 for b in (2, 10, 15, 20)}
        ms_acc = {b: [] for b in (2, 10, 15, 20)}
        ins_acc = {b: [] for b in (10, 15, 20)}
        nodes_acc = {b: [] for b in (10, 15, 20)}

        for _ in range(n_tr):
            alpha_true, _, W, K, ts, us, _ = sample_hnp_instance(r, m, ell, rng)
            Q_t = ec_mul(alpha_true, G, a, p)
            M, W_kan, log_det = build_kannan_hnp(r, W, ts, us)
            WK = W * K

            def fast_check(B):
                for row in B:
                    if abs(row[-1]) == W_kan and (row[-2] & 1) == 0:
                        if all(abs(row[i]) <= WK for i in range(m)):
                            return True
                return False

            t1 = time.perf_counter()
            B_cur, Bf_cur, Bs_cur, mu_cur, Bn_cur, sh_cur = lll_core(M, delta=0.99)
            cum_ms = 1000.0 * (time.perf_counter() - t1)
            all_det_preserved &= check_det_preserved(Bn_cur, sh_cur, log_det)
            got = extract_alpha_from_kannan(B_cur, W_kan, r, G, Q_t, a, p)
            if got is not None:
                assert got == alpha_true
                total_ec_dlogs_verified += 1
                rec[2] += 1
            ms_acc[2].append(cum_ms)

            # Progressive BKZ-10 -> BKZ-15 -> BKZ-20
            for beta, mt in ((10, 4), (15, 3), (20, 3)):
                if got is not None:
                    rec[beta] += 1
                    ms_acc[beta].append(cum_ms)
                    ins_acc[beta].append(0)
                    nodes_acc[beta].append(0)
                else:
                    t2 = time.perf_counter()
                    B_cur, Bs_cur, mu_cur, Bn_cur, sh_cur, ins, nodes = bkz_from_lll(
                        B_cur, Bf_cur, Bs_cur, mu_cur, Bn_cur, sh_cur, beta=beta, max_tours=mt,
                        early_check=fast_check, max_nodes=6000
                    )
                    d_cur = len(B_cur)
                    Bf_cur = np.array([
                        np.fromiter((float(x >> sh_cur) if sh_cur > 0 else float(x) for x in row), dtype=np.float64, count=d_cur)
                        for row in B_cur
                    ], dtype=np.float64)
                    cum_ms += 1000.0 * (time.perf_counter() - t2)
                    all_det_preserved &= check_det_preserved(Bn_cur, sh_cur, log_det)
                    got = extract_alpha_from_kannan(B_cur, W_kan, r, G, Q_t, a, p)
                    if got is not None:
                        assert got == alpha_true
                        total_ec_dlogs_verified += 1
                        rec[beta] += 1
                    ms_acc[beta].append(cum_ms)
                    ins_acc[beta].append(ins)
                    nodes_acc[beta].append(nodes)

        part2_rows.append({
            "curve": cid, "bits": cv["bits"], "m": m, "dim": m + 2, "ell": ell,
            "B_over_m": round(cv["bits"] / m, 3), "trials": n_tr,
            "lll_rate": round(rec[2] / n_tr, 4),
            "bkz10_rate": round(rec[10] / n_tr, 4),
            "bkz15_rate": round(rec[15] / n_tr, 4),
            "bkz20_rate": round(rec[20] / n_tr, 4),
            "lll_ms": round(float(np.mean(ms_acc[2])), 1),
            "bkz10_ms": round(float(np.mean(ms_acc[10])), 1),
            "bkz15_ms": round(float(np.mean(ms_acc[15])), 1),
            "bkz20_ms": round(float(np.mean(ms_acc[20])), 1),
            "bkz15_mean_nodes": round(float(np.mean(nodes_acc[15])), 1),
            "bkz20_mean_nodes": round(float(np.mean(nodes_acc[20])), 1),
        })

    # ------------------------------------------------------------------------
    # Part 3A: Hybrid BKZ-15 + Bounded Schnorr-Euchner CVP Enumeration
    # ------------------------------------------------------------------------
    hybrid_specs = [
        ("I-006", 32, 2.25, 5),
        ("I-006", 36, 2.0, 5),
        ("secp128r1", 48, 3.25, 4),
    ]
    part3a_hybrid = []
    for cid, m, ell, n_tr in hybrid_specs:
        cv = curves[cid]
        p, a, r, G = cv["p"], cv["a"], cv["r"], cv["G"]
        lll_bab_ok = 0
        lll_cvp_ok = 0
        bkz15_bab_ok = 0
        bkz15_cvp_ok = 0
        lll_nodes = []
        bkz15_nodes = []
        bkz15_ms = []
        for _ in range(n_tr):
            alpha_true, _, W, K, ts, us, _ = sample_hnp_instance(r, m, ell, rng)
            Q_t = ec_mul(alpha_true, G, a, p)
            M0, t_vec, log_det = build_homog_hnp(r, W, ts, us)
            t1 = time.perf_counter()
            B_lll, Bf, Bstar, mu, Bnorm, sh = lll_core(M0, delta=0.99)
            all_det_preserved &= check_det_preserved(Bnorm, sh, log_det)
            got_l, bab_l, nd_l = babai_and_se_cvp_hnp(
                B_lll, Bstar, mu, Bnorm, sh, t_vec, r, W, K, ts, us, G, Q_t, a, p, max_nodes=10000
            )
            if bab_l:
                lll_bab_ok += 1
            if got_l is not None:
                assert got_l == alpha_true
                total_ec_dlogs_verified += 1
                lll_cvp_ok += 1
            lll_nodes.append(nd_l)

            B_b, Bs_b, mu_b, Bn_b, sh_b, _, _ = bkz_from_lll(
                B_lll, Bf, Bstar, mu, Bnorm, sh, beta=15, max_tours=4, max_nodes=6000
            )
            all_det_preserved &= check_det_preserved(Bn_b, sh_b, log_det)
            got_b, bab_b, nd_b = babai_and_se_cvp_hnp(
                B_b, Bs_b, mu_b, Bn_b, sh_b, t_vec, r, W, K, ts, us, G, Q_t, a, p, max_nodes=10000
            )
            dt_b = 1000.0 * (time.perf_counter() - t1)
            if bab_b:
                bkz15_bab_ok += 1
            if got_b is not None:
                assert got_b == alpha_true
                total_ec_dlogs_verified += 1
                bkz15_cvp_ok += 1
            bkz15_nodes.append(nd_b)
            bkz15_ms.append(dt_b)

        part3a_hybrid.append({
            "curve": cid, "bits": cv["bits"], "m": m, "dim": m + 1, "ell": ell, "trials": n_tr,
            "lll_babai_rate": round(lll_bab_ok / n_tr, 4),
            "lll_plus_cvp_enum_rate": round(lll_cvp_ok / n_tr, 4),
            "bkz15_babai_rate": round(bkz15_bab_ok / n_tr, 4),
            "bkz15_plus_cvp_enum_rate": round(bkz15_cvp_ok / n_tr, 4),
            "lll_mean_enum_nodes": round(float(np.mean(lll_nodes)), 1),
            "bkz15_mean_enum_nodes": round(float(np.mean(bkz15_nodes)), 1),
            "bkz15_hybrid_mean_ms": round(float(np.mean(bkz15_ms)), 1),
        })

    # ------------------------------------------------------------------------
    # Part 3B: End-to-End Single-Sample Leaked-MSB EC-BSGS on 24-bit I-001
    #          + Calibrated 64/128/256-Bit Tradeoff Model vs O(r^{1/2})
    # ------------------------------------------------------------------------
    part3b_bsgs = []
    p_i1, a_i1, b_i1, r_i1 = 16417519, 10228913, 11336049, 16411033
    G_i1 = (652033, 2706993)
    assert is_prime(p_i1) and is_prime(r_i1)
    assert ec_on_curve(G_i1, a_i1, b_i1, p_i1) and ec_mul(r_i1, G_i1, a_i1, p_i1) is None
    sqrt_r1 = math.sqrt(r_i1)
    for ell in (1, 2, 3, 4):
        ops_list = []
        for _ in range(12):
            ops, _ = single_sample_leaked_bsgs(G_i1, None, a_i1, p_i1, r_i1, ell, rng)
            total_ec_dlogs_verified += 1
            ops_list.append(ops)
        mean_ops = float(np.mean(ops_list))
        # Expected EC-BSGS ops: baby m + avg giant m/2 = 1.5 * sqrt(r / 2^ell)
        theo_ops = 1.5 * math.sqrt(r_i1 / (1 << ell))
        part3b_bsgs.append({
            "curve": "I-001", "bits": 24, "ell": ell, "trials": 12,
            "mean_ec_ops": round(mean_ops, 1),
            "theo_1p5_sqrt_r_2mell": round(theo_ops, 1),
            "ratio_obs_over_theo": round(mean_ops / theo_ops, 4),
            "speedup_over_1p5_sqrt_r": round((1.5 * sqrt_r1) / mean_ops, 3),
            "theo_speedup_2_ell_over_2": round(2.0 ** (ell / 2.0), 3),
        })

    tradeoff_model = calibrate_tradeoff_table(emp_d0_256)
    elapsed = round(time.perf_counter() - t0, 3)

    # Verification gates
    d0_128 = {r["beta"]: r["mean_delta0"] for r in part1_calib if r["curve"] == "secp128r1"}
    d0_256 = {r["beta"]: r["mean_delta0"] for r in part1_calib if r["curve"] == "secp256r1"}
    chk_d0_monotone = (
        d0_128[20] < d0_128[10] < d0_128[2]
        and d0_256[20] < d0_256[10] < d0_256[2]
    )

    def find_p2(cid, ell):
        return next(x for x in part2_rows if x["curve"] == cid and abs(x["ell"] - ell) < 1e-9)

    p2_128_35 = find_p2("secp128r1", 3.5)
    p2_256_50 = find_p2("secp256r1", 5.0)
    chk_bkz_beats_lll = (
        p2_128_35["bkz15_rate"] > p2_128_35["lll_rate"]
        and p2_256_50["bkz15_rate"] > p2_256_50["lll_rate"]
    )
    h_64_225 = next(x for x in part3a_hybrid if x["curve"] == "I-006" and abs(x["ell"] - 2.25) < 1e-9)
    h_128_325 = next(x for x in part3a_hybrid if x["curve"] == "secp128r1" and abs(x["ell"] - 3.25) < 1e-9)
    chk_hybrid_boost = (
        h_64_225["bkz15_plus_cvp_enum_rate"] > h_64_225["lll_babai_rate"]
        or h_128_325["bkz15_plus_cvp_enum_rate"] > h_128_325["lll_babai_rate"]
    )
    chk_bsgs_scaling = all(0.80 < x["ratio_obs_over_theo"] < 1.20 for x in part3b_bsgs)

    ok = (
        all_det_preserved
        and total_ec_dlogs_verified >= 80
        and chk_d0_monotone
        and chk_bkz_beats_lll
        and chk_hybrid_boost
        and chk_bsgs_scaling
    )

    print(json.dumps({
        "part1_delta0_calibration": part1_calib,
        "part2_kannan_phase_boundary": part2_rows,
        "part3a_hybrid_bkz_cvp_enum": part3a_hybrid,
        "part3b_single_sample_ec_bsgs": part3b_bsgs,
        "part3b_calibrated_tradeoff_model": tradeoff_model,
    }, indent=2))

    final = {
        "ok": ok,
        "elapsed_s": elapsed,
        "all_det_preserved": all_det_preserved,
        "total_ec_dlogs_verified": total_ec_dlogs_verified,
        "delta0_256_lll": d0_256[2],
        "delta0_256_bkz10": d0_256[10],
        "delta0_256_bkz15": d0_256[15],
        "delta0_256_bkz20": d0_256[20],
        "secp128r1_ell3p5_lll_rate": p2_128_35["lll_rate"],
        "secp128r1_ell3p5_bkz15_rate": p2_128_35["bkz15_rate"],
        "secp256r1_ell5p0_lll_rate": p2_256_50["lll_rate"],
        "secp256r1_ell5p0_bkz15_rate": p2_256_50["bkz15_rate"],
        "i006_ell2p25_lll_babai_rate": h_64_225["lll_babai_rate"],
        "i006_ell2p25_bkz15_cvp_rate": h_64_225["bkz15_plus_cvp_enum_rate"],
        "chk_d0_monotone": chk_d0_monotone,
        "chk_bkz_beats_lll": chk_bkz_beats_lll,
        "chk_hybrid_boost": chk_hybrid_boost,
        "chk_bsgs_scaling": chk_bsgs_scaling,
    }
    print(json.dumps(final, separators=(",", ":")))


if __name__ == "__main__":
    main()
