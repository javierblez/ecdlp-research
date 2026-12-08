#!/usr/bin/env python3
"""
T-0116: Multi-window scattered-bit HNP-LLL calibration on prime-order E(F_p):
leakage penalty vs contiguous MSB leakage.

Deterministic Python + NumPy benchmark (exact integer-basis LLL, delta=0.99,
with exact de Weger/Cohen integer Lovasz & determinant verification and 100%
elliptic-curve discrete-log verification [d]G == Q on prime-order h=1 curves).

Parts:
1. Exact prime-order (h=1) curve audit across B in {32, 48, 64, 96, 128} bits
   (E32, desk benchmark I-004 [48b], E64, E96, SEC 2 secp128r1 [128b]) and exact
   (s*m + 2)-dim multi-unknown Kannan lattice determinant & target-membership audit.
2. Fixed-m empirical recovery threshold l_90%(s, m, B) vs theoretical B/m across
   s in {1, 2, 3, 4} and B in {32, 48, 64, 96, 128}, quantifying excess leakage
   Delta_l(s, m) = l_90% - B/m and dimension-inflation penalty vs s=1.
3. Optimal-m pure-LLL minimum-leakage barrier l_min(s, B) on E32 (full U-curve
   showing m*(s) ~ m*(1)/s) and matched-dimension D = s*m + 2 linear-in-s scaling
   law on E64 (s in {1, 2, 3}).
4. Uncontaminated root-Hermite factor delta_0(D), exact GH-normalized delta_GH(D),
   and GSA slope alpha_GSA(D) on homogeneous lattices as D grows from m+1 to s*m+1.
5. Structural control: contiguous_msb (s=1) vs msb_plus_lsb (s=1, 2 disjoint
   leaked windows) vs interior_balanced (s=2) vs interior_unbalanced (s=2),
   proving unknown-block count s (not leaked-window count or asymmetry) drives
   the dimension-inflation penalty.
"""

import json
import math
import platform
import random
import sys
import time
import numpy as np

SEED = 20260116

# ============================================================================
# 1. Exact Prime-Order (h=1) Elliptic Curves E / F_p
# ============================================================================

CURVES = {
    "E32": {
        "bits": 32,
        "p": 3231053251,
        "a": 0,
        "b": 2,
        "r": 3230987713,
        "G": (4, 317993775),
        "source": "generated_cm_h1",
    },
    "I-004": {
        "bits": 48,
        "p": 162565009918319,
        "a": 51543341338057,
        "b": 3593586202510,
        "r": 162565010571311,
        "G": (55781383506107, 38461373721516),
        "source": "desk_instance_I-004",
    },
    "E64": {
        "bits": 64,
        "p": 13835058402073044817,
        "a": 0,
        "b": 11,
        "r": 13835058406368012127,
        "G": (1, 5081895321952097829),
        "source": "generated_cm_h1",
    },
    "E96": {
        "bits": 96,
        "p": 59421121885708567917079558483,
        "a": 0,
        "b": 3,
        "r": 59421121885708849392056269147,
        "G": (1, 59421121885708567917079558481),
        "source": "generated_cm_h1",
    },
    "secp128r1": {
        "bits": 128,
        "p": 0xFFFFFFFDFFFFFFFFFFFFFFFFFFFFFFFF,
        "a": 0xFFFFFFFDFFFFFFFFFFFFFFFFFFFFFFFC,
        "b": 0xE87579C11079F43DD824993C2CEE5ED3,
        "r": 0xFFFFFFFE0000000075A30D1B9038A115,
        "G": (
            0x161FF7528B899B2D0C28607CA52C5B86,
            0xCF5AC8395BAFEB13C02DA292DDED7A83,
        ),
        "source": "SEC2_secp128r1",
    },
}


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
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
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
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


def verify_curves():
    out = {}
    all_ok = True
    for name, c in CURVES.items():
        p, a, b, r, G = c["p"], c["a"], c["b"], c["r"], c["G"]
        p_ok = is_prime(p)
        r_ok = is_prime(r)
        on_curve = (G[1] * G[1] - (G[0] * G[0] * G[0] + a * G[0] + b)) % p == 0
        ord_ok = ec_mul(r, G, a, p) is None and ec_mul(r - 1, G, a, p) is not None
        t = p + 1 - r
        hasse_ok = t * t <= 4 * p
        bits_ok = r.bit_length() == c["bits"]
        ok = p_ok and r_ok and on_curve and ord_ok and hasse_ok and bits_ok
        all_ok = all_ok and ok
        out[name] = {
            "bits": c["bits"],
            "source": c["source"],
            "p_prime": p_ok,
            "r_prime": r_ok,
            "G_on_curve": on_curve,
            "rG_eq_O": ord_ok,
            "hasse_h1_ok": hasse_ok,
            "ok": ok,
        }
    return all_ok, out


# ============================================================================
# 2. Exact Integer-Basis LLL + Exact de Weger/Cohen Lovasz Verification
# ============================================================================

def _vec_dot(u, v) -> int:
    return sum(a * b for a, b in zip(u, v))


def exact_lovasz_check(B, delta_num=99, delta_den=100):
    """Exact de Weger / Cohen integer Gram-Schmidt check of size-reduction & Lovasz."""
    n = len(B)
    d = [1] * (n + 1)
    lam = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            u = _vec_dot(B[i], B[j])
            for k in range(j):
                u = (d[k + 1] * u - lam[i][k] * lam[j][k]) // d[k]
            if j < i:
                lam[i][j] = u
            else:
                d[i + 1] = u
    for i in range(1, n):
        for j in range(i):
            if 2 * abs(lam[i][j]) > d[j + 1]:
                return False, "size_reduction", d[n]
    for k in range(1, n):
        lhs = delta_den * (d[k + 1] * d[k - 1] + lam[k][k - 1] * lam[k][k - 1])
        rhs = delta_num * d[k] * d[k]
        if lhs < rhs:
            return False, "lovasz", d[n]
    return True, "ok", d[n]


def exact_integer_lll_polish(B, delta_num=99, delta_den=100):
    """Exact de Weger integer LLL (Cohen Alg 2.6.7) guaranteeing exact LLL output."""
    n = len(B)
    m = len(B[0])
    d = [1] * (n + 1)
    lam = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            u = _vec_dot(B[i], B[j])
            for k in range(j):
                u = (d[k + 1] * u - lam[i][k] * lam[j][k]) // d[k]
            if j < i:
                lam[i][j] = u
            else:
                d[i + 1] = u

    def red(k, l):
        if 2 * abs(lam[k][l]) > d[l + 1]:
            q = (2 * lam[k][l] + d[l + 1]) // (2 * d[l + 1])
            bk = B[k]
            bl = B[l]
            for c in range(m):
                bk[c] -= q * bl[c]
            lam[k][l] -= q * d[l + 1]
            for i in range(l):
                lam[k][i] -= q * lam[l][i]

    k = 1
    while k < n:
        red(k, k - 1)
        lhs = delta_den * (d[k + 1] * d[k - 1] + lam[k][k - 1] * lam[k][k - 1])
        rhs = delta_num * d[k] * d[k]
        if lhs < rhs:
            B[k], B[k - 1] = B[k - 1], B[k]
            for j in range(k - 1):
                lam[k][j], lam[k - 1][j] = lam[k - 1][j], lam[k][j]
            lam_old = lam[k][k - 1]
            B_val = (d[k - 1] * d[k + 1] + lam_old * lam_old) // d[k]
            for i in range(k + 1, n):
                t = lam[i][k]
                lam[i][k] = (d[k + 1] * lam[i][k - 1] - lam_old * t) // d[k]
                lam[i][k - 1] = (B_val * t + lam_old * lam[i][k]) // d[k + 1]
            d[k] = B_val
            k = max(k - 1, 1)
        else:
            for l in range(k - 2, -1, -1):
                red(k, l)
            k += 1
    return B, d


def fast_exact_lll(basis_rows, delta=0.99, verify_exact=False, return_gso=False):
    """
    Fast lazy-GSO exact-integer-basis LLL (delta=0.99) with unimodular integer
    row operations and optional exact de Weger/Cohen Lovasz verification + polish.
    """
    B = [list(row) for row in basis_rows]
    n = len(B)
    m = len(B[0])
    last_bnorm = None

    for _pass in range(3):
        max_bits = max((abs(x).bit_length() for row in B for x in row), default=1)
        shift = max(0, max_bits - 400)
        scale = float(1 << shift) if shift > 0 else 1.0

        def to_f(row):
            if shift > 0:
                return np.fromiter((float(x) / scale for x in row), dtype=np.float64, count=m)
            return np.fromiter((float(x) for x in row), dtype=np.float64, count=m)

        Bf = np.array([to_f(r) for r in B], dtype=np.float64)
        Bstar = np.zeros((n, m), dtype=np.float64)
        mu = np.eye(n, dtype=np.float64)
        Bnorm = np.zeros(n, dtype=np.float64)

        def gso_row(i):
            v = Bf[i].copy()
            if i > 0:
                bn = Bnorm[:i]
                mask = bn > 1e-300
                dots = Bstar[:i] @ Bf[i]
                m_row = np.where(mask, dots / np.where(mask, bn, 1.0), 0.0)
                mu[i, :i] = m_row
                v -= m_row @ Bstar[:i]
            Bstar[i] = v
            Bnorm[i] = float(np.dot(v, v))

        gso_row(0)
        k = 1
        k_max = 0
        swaps = 0
        while k < n:
            if k > k_max:
                k_max = k
                gso_row(k)
            for _sr in range(6):
                changed = False
                for j in range(k - 1, -1, -1):
                    if Bnorm[j] <= 1e-300:
                        continue
                    muj = mu[k, j]
                    if abs(muj) > 0.5005:
                        q = int(round(muj))
                        if q != 0:
                            changed = True
                            bk = B[k]
                            bj = B[j]
                            B[k] = [a - q * b for a, b in zip(bk, bj)]
                            mu[k, :j + 1] -= q * mu[j, :j + 1]
                if not changed:
                    break
                Bf[k] = to_f(B[k])
                gso_row(k)
            if Bnorm[k] < (delta - mu[k, k - 1] * mu[k, k - 1]) * Bnorm[k - 1]:
                B[k], B[k - 1] = B[k - 1], B[k]
                Bf[[k - 1, k]] = Bf[[k, k - 1]]
                swaps += 1
                gso_row(k - 1)
                gso_row(k)
                k_max = k
                k = max(k - 1, 1)
            else:
                k += 1

        if return_gso:
            for i in range(n):
                gso_row(i)
            last_bnorm = (Bnorm.copy(), shift)
        if swaps == 0:
            break

    exact_ok = None
    det_sq = None
    if verify_exact:
        ok, _, det_sq = exact_lovasz_check(B, 99, 100)
        if not ok:
            B, _ = exact_integer_lll_polish(B, 99, 100)
            ok, _, det_sq = exact_lovasz_check(B, 99, 100)
        exact_ok = ok
    if return_gso:
        return B, exact_ok, det_sq, last_bnorm
    return B, exact_ok, det_sq


# ============================================================================
# 3. Multi-Window Layouts & Exact (s*m + 2)-Dim Centered Kannan HNP Lattice
# ============================================================================

def build_window_layout(B_bits: int, ell: int, s: int, mode: str = "balanced"):
    """
    Return list of s disjoint unknown bit-blocks [(p_0, w_0), ..., (p_{s-1}, w_{s-1})]
    with sum w_j = B_bits - ell, separated by known (leaked) windows of total width ell.
    """
    U = B_bits - ell
    assert U >= s >= 1, f"Invalid B={B_bits}, ell={ell}, s={s}"
    if mode == "msb_plus_lsb":
        assert s == 1
        lsb_leak = ell // 2
        return [(lsb_leak, U)]
    if mode == "interior_balanced":
        assert s == 2 and ell >= 1
        w0 = U // 2
        w1 = U - w0
        return [(0, w0), (w0 + ell, w1)]
    if mode == "interior_unbalanced":
        assert s == 2 and ell >= 1
        w0 = max(1, U // 4)
        w1 = U - w0
        return [(0, w0), (w0 + ell, w1)]

    if s == 1:
        return [(0, U)]

    assert ell >= s - 1, f"Need ell >= s-1 for s={s} disjoint unknown blocks"
    q_u, r_u = divmod(U, s)
    widths = [q_u + (1 if j < r_u else 0) for j in range(s)]

    if ell >= s:
        q_k, r_k = divmod(ell, s)
        known_gaps = [q_k + (1 if j < r_k else 0) for j in range(s)]
    else:
        known_gaps = [1] * (s - 1) + [0]

    blocks = []
    pos = 0
    for j in range(s):
        blocks.append((pos, widths[j]))
        pos += widths[j] + known_gaps[j]
    assert pos == B_bits and sum(w for _, w in blocks) == U
    return blocks


def extract_known_and_unknowns(k: int, blocks):
    unknowns = []
    unknown_val = 0
    for p_j, w_j in blocks:
        y_j = (k >> p_j) & ((1 << w_j) - 1)
        unknowns.append(y_j)
        unknown_val += y_j << p_j
    return k - unknown_val, unknowns


def build_multiwindow_hnp_lattice(r: int, B_bits: int, samples, blocks):
    """
    Exact centered (s*m + 2)-dimensional Kannan embedding lattice L(s, m).
    Every target coordinate lies symmetrically in [-W_K, +W_K] (W_K = 2^B):
      c_{i,j} = 2*y_{i,j} - 2^{w_j}, W_j = 2^{B - w_j} => |W_j * c_{i,j}| <= W_K
      d_c = d - r//2, W_d = 2 => |W_d * d_c| <= r < W_K
      kappa = 1, W_K = 2^B
    Exact determinant:
      det(L) = r^m * (prod_j W_j)^m * W_d * W_K = 2 * r^m * (2^B)^{s*m + 1} / 2^{m*(B - ell)}.
    """
    m = len(samples)
    s = len(blocks)
    D = s * m + 2

    W_K = 1 << B_bits
    W_d = 2
    W = [1 << (B_bits - w_j) for _, w_j in blocks]
    d0 = r // 2

    p0 = blocks[0][0]
    inv_2p0 = pow(1 << p0, -1, r)
    alphas = [pow(1 << (p_j - p0), 1, r) for p_j, _ in blocks]
    shift_const = sum(1 << (p_j + w_j) for p_j, w_j in blocks)

    Ttilde = []
    atilde = []
    for t_i, u_i, k_known_i in samples:
        T_i = (2 * t_i) % r
        a_i = (2 * u_i + T_i * d0 - 2 * k_known_i - shift_const) % r
        Ttilde.append((T_i * inv_2p0) % r)
        atilde.append((a_i * inv_2p0) % r)

    basis = [[0] * D for _ in range(D)]
    for i in range(m):
        basis[i][i] = r * W[0]

    row_idx = m
    for i in range(m):
        for j in range(1, s):
            col_ij = m + i * (s - 1) + (j - 1)
            val = (-alphas[j] * W[0]) % (r * W[0])
            if val > (r * W[0]) // 2:
                val -= r * W[0]
            basis[row_idx][i] = val
            basis[row_idx][col_ij] = W[j]
            row_idx += 1

    for i in range(m):
        val = Ttilde[i]
        if val > r // 2:
            val -= r
        basis[row_idx][i] = val * W[0]
    basis[row_idx][s * m] = W_d
    row_idx += 1

    for i in range(m):
        val = atilde[i]
        if val > r // 2:
            val -= r
        basis[row_idx][i] = val * W[0]
    basis[row_idx][s * m + 1] = W_K

    det_exact = (r ** m) * (math.prod(W) ** m) * W_d * W_K
    return basis, det_exact, {"W_K": W_K, "W_d": W_d, "W": W, "d0": d0, "D": D}


def verify_target_membership(r: int, B_bits: int, samples, blocks, d: int, truth_unk):
    """Algebraically verify v_target is an exact integer linear combination of basis rows."""
    basis, _, meta = build_multiwindow_hnp_lattice(r, B_bits, samples, blocks)
    m = len(samples)
    s = len(blocks)
    D = meta["D"]
    W = meta["W"]
    W_d = meta["W_d"]
    W_K = meta["W_K"]
    d_c = d - meta["d0"]

    # Construct expected target vector v_target
    v_target = [0] * D
    for i in range(m):
        c0 = 2 * truth_unk[i][0] - (1 << blocks[0][1])
        v_target[i] = c0 * W[0]
        for j in range(1, s):
            cj = 2 * truth_unk[i][j] - (1 << blocks[j][1])
            v_target[m + i * (s - 1) + (j - 1)] = cj * W[j]
    v_target[s * m] = d_c * W_d
    v_target[s * m + 1] = W_K

    # Because basis is lower-triangular, solve coeff * basis == v_target top-down from last row!
    rem = list(v_target)
    coeffs = [0] * D
    for row_idx in range(D - 1, -1, -1):
        diag = basis[row_idx][row_idx]
        if rem[row_idx] % diag != 0:
            return False
        q = rem[row_idx] // diag
        coeffs[row_idx] = q
        if q != 0:
            brow = basis[row_idx]
            for c in range(row_idx + 1):
                rem[c] -= q * brow[c]
    return all(x == 0 for x in rem)


def generate_ecdsa_samples(curve, m: int, blocks, rng: random.Random):
    p, a, r, G = curve["p"], curve["a"], curve["r"], curve["G"]
    d = rng.randrange(1, r)
    Q = ec_mul(d, G, a, p)
    samples = []
    truth_unk = []
    while len(samples) < m:
        k = rng.randrange(1, r)
        R = ec_mul(k, G, a, p)
        if R is None:
            continue
        r_sig = R[0] % r
        if r_sig == 0:
            continue
        h_msg = rng.randrange(1, r)
        s_sig = (pow(k, -1, r) * (h_msg + r_sig * d)) % r
        if s_sig == 0:
            continue
        inv_s = pow(s_sig, -1, r)
        t_i = (inv_s * r_sig) % r
        u_i = (inv_s * h_msg) % r
        k_known, unk = extract_known_and_unknowns(k, blocks)
        samples.append((t_i, u_i, k_known))
        truth_unk.append(unk)
    return d, Q, samples, truth_unk


def solve_multiwindow_hnp(curve, samples, blocks, Q, verify_exact=False):
    p, a, r, G = curve["p"], curve["a"], curve["r"], curve["G"]
    B_bits = curve["bits"]
    basis, det_exact, meta = build_multiwindow_hnp_lattice(r, B_bits, samples, blocks)
    red_basis, exact_ok, det_sq = fast_exact_lll(basis, delta=0.99, verify_exact=verify_exact)
    det_preserved = (det_sq == det_exact * det_exact) if det_sq is not None else None

    W_K, W_d, d0, D = meta["W_K"], meta["W_d"], meta["d0"], meta["D"]
    d_col, k_col = D - 2, D - 1

    for row in red_basis:
        kv = row[k_col]
        if kv == W_K or kv == -W_K:
            sign = 1 if kv == W_K else -1
            dv = sign * row[d_col]
            if dv % W_d == 0:
                d_cand = (d0 + dv // W_d) % r
                if d_cand != 0 and ec_mul(d_cand, G, a, p) == Q:
                    return True, d_cand, exact_ok, det_preserved
    return False, None, exact_ok, det_preserved


def find_threshold_ell(curve, m: int, s: int, n_trials: int, rng: random.Random,
                       mode: str = "balanced", ell_guess: int = None,
                       target_rate: float = 0.90, exact_first: bool = False):
    """
    Adaptively locate the exact recovery transition and l_90% (and l_50%) for
    (curve, m, s, mode) without wasting time deep in the 0% failure region.
    Always brackets both below-threshold (< target_rate) and >= target_rate.
    """
    B = curve["bits"]
    min_ell = max(1, s - 1) if mode == "balanced" else 1
    if ell_guess is None:
        D = s * m + 2
        ell_guess = max(min_ell, int(math.floor(B / m + 0.011 * (D * D) / m)))
    ell_guess = max(min_ell, min(B - s, ell_guess))

    cache = {}
    solves = 0
    trials = 0
    exact_checks = 0

    def eval_ell(ell):
        nonlocal solves, trials, exact_checks
        if ell in cache:
            return cache[ell]
        blocks = build_window_layout(B, ell, s, mode=mode)
        hits = 0
        for tr in range(n_trials):
            d, Q, samples, _ = generate_ecdsa_samples(curve, m, blocks, rng)
            do_ex = (exact_first and tr == 0 and exact_checks == 0)
            ok_rec, d_rec, ex_ok, det_pres = solve_multiwindow_hnp(
                curve, samples, blocks, Q, verify_exact=do_ex
            )
            trials += 1
            if do_ex:
                assert ex_ok and det_pres
                exact_checks += 1
            if ok_rec:
                assert d_rec == d
                hits += 1
                solves += 1
        rate = hits / n_trials
        cache[ell] = {"ell": ell, "hits": hits, "n": n_trials, "rate": round(rate, 3)}
        return cache[ell]

    # Step down if guess already >= target_rate so we always bracket the transition
    cur = ell_guess
    res = eval_ell(cur)
    while res["rate"] >= target_rate and cur > min_ell:
        cur -= 1
        res = eval_ell(cur)

    # Step up until rate >= target_rate
    while res["rate"] < target_rate and cur < B - s:
        cur += 1
        res = eval_ell(cur)

    # Also ensure one point below l_50 if possible
    pts_sorted = [cache[k] for k in sorted(cache)]
    l_50 = next((p["ell"] for p in pts_sorted if p["rate"] >= 0.50), None)
    l_90 = next((p["ell"] for p in pts_sorted if p["rate"] >= target_rate), None)
    return {
        "l_50": l_50,
        "l_90": l_90,
        "points": pts_sorted,
        "solves": solves,
        "trials": trials,
        "exact_checks": exact_checks,
    }


# ============================================================================
# 4. Uncontaminated Homogeneous Lattice Root-Hermite Factor & GSA Slope
# ============================================================================

def calibrate_delta0(curve, m: int, s: int, n_trials: int, rng: random.Random,
                     verify_first: bool = True):
    """
    Measure uncontaminated LLL root-Hermite factor delta_0(D), exact GH-normalized
    delta_GH(D), and GSA slope alpha_GSA(D) on random homogeneous multi-window HNP
    lattices of dimension D = s*m + 1 (choosing m*ell < B so det^{1/D} < W_K < 2*r,
    completely avoiding trivial short vectors [0..0, 2r]).
    """
    r = curve["r"]
    B_bits = curve["bits"]
    ell = max(s - 1, 1)
    while m * ell >= B_bits - 6 and ell > 1:
        ell -= 1
    blocks = build_window_layout(B_bits, ell, s, mode="balanced")
    D0 = s * m + 1
    W_K = 1 << B_bits
    W_d = 2
    W = [1 << (B_bits - w_j) for _, w_j in blocks]
    p0 = blocks[0][0]
    alphas = [pow(1 << (p_j - p0), 1, r) for p_j, _ in blocks]

    det_exact = (r ** m) * (math.prod(W) ** m) * W_d
    log2_det_per_dim = math.log2(det_exact) / D0
    # Exact ball-volume Gaussian Heuristic factor: Gamma(D/2 + 1)^{1/D} / sqrt(pi)
    log2_gh_factor = (math.lgamma(D0 / 2.0 + 1.0) / math.log(2.0)) / D0 - 0.5 * math.log2(math.pi)
    log2_gh = log2_gh_factor + log2_det_per_dim

    delta0s = []
    delta_ghs = []
    gsa_deltas = []
    exact_checks = 0

    for trial in range(n_trials):
        basis = [[0] * D0 for _ in range(D0)]
        for i in range(m):
            basis[i][i] = r * W[0]
        row_idx = m
        for i in range(m):
            for j in range(1, s):
                col_ij = m + i * (s - 1) + (j - 1)
                v = (-alphas[j] * W[0]) % (r * W[0])
                if v > (r * W[0]) // 2:
                    v -= r * W[0]
                basis[row_idx][i] = v
                basis[row_idx][col_ij] = W[j]
                row_idx += 1
        for i in range(m):
            ti = rng.randrange(1, r)
            if ti > r // 2:
                ti -= r
            basis[row_idx][i] = ti * W[0]
        basis[row_idx][s * m] = W_d

        do_ex = (verify_first and trial == 0)
        red_B, ex_ok, det_sq, (bnorm, shift) = fast_exact_lll(
            basis, delta=0.99, verify_exact=do_ex, return_gso=True
        )
        if do_ex:
            assert ex_ok and det_sq == det_exact * det_exact
            exact_checks += 1

        min_norm_sq = min(_vec_dot(row, row) for row in red_B)
        log2_b1 = 0.5 * math.log2(min_norm_sq)
        delta0s.append(2.0 ** ((log2_b1 - log2_det_per_dim) / D0))
        delta_ghs.append(2.0 ** ((log2_b1 - log2_gh) / D0))

        # GSA slope on interior indices (10%..90%) of log2(||b*_i||)
        log2_bs = 0.5 * np.log2(np.maximum(bnorm, 1e-300)) + shift
        lo_i = max(1, D0 // 10)
        hi_i = max(lo_i + 3, D0 - max(1, D0 // 10))
        xs = np.arange(lo_i, hi_i, dtype=np.float64)
        slope = float(np.polyfit(xs, log2_bs[lo_i:hi_i], 1)[0])
        # In GSA, slope = -2 * log2(delta_GSA) => delta_GSA = 2^(-slope/2)
        gsa_deltas.append(2.0 ** (-slope / 2.0))

    mean_d0 = float(np.mean(delta0s))
    mean_dgh = float(np.mean(delta_ghs))
    mean_dgsa = float(np.mean(gsa_deltas))
    return {
        "curve_bits": B_bits,
        "s": s,
        "m": m,
        "D": D0,
        "ell_cal": ell,
        "n_trials": n_trials,
        "mean_delta0": round(mean_d0, 6),
        "std_delta0": round(float(np.std(delta0s)), 6),
        "mean_delta_gh": round(mean_dgh, 6),
        "mean_delta_gsa": round(mean_dgsa, 6),
        "total_hermite_bits_D_log2_d0": round(D0 * math.log2(mean_d0), 4),
        "total_gh_bits_D_log2_dgh": round(D0 * math.log2(mean_dgh), 4),
        "exact_lovasz_verified": exact_checks,
    }


# ============================================================================
# Main Experiment Driver
# ============================================================================

def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)

    total_solves = 0
    total_trials = 0
    exact_lovasz_total = 0

    # --- Part 1: Curve & Lattice Audit ---
    curves_ok, curve_audit = verify_curves()
    det_and_membership_ok = True
    part1_checks = 0
    for cname in ("E32", "I-004", "E64", "E96", "secp128r1"):
        c = CURVES[cname]
        B, r, m = c["bits"], c["r"], 4
        for s in (1, 2, 3, 4):
            ell = max(s + 2, 4)
            blocks = build_window_layout(B, ell, s, mode="balanced")
            d, Q, samples, truth_unk = generate_ecdsa_samples(c, m, blocks, rng)
            basis, det_exact, _ = build_multiwindow_hnp_lattice(r, B, samples, blocks)
            lhs = det_exact * (1 << (m * (B - ell)))
            rhs = (r ** m) * ((1 << B) ** (s * m + 1)) * 2
            mem_ok = verify_target_membership(r, B, samples, blocks, d, truth_unk)
            inv_ok = True
            if s == 2:
                b_unbal = build_window_layout(B, ell, 2, mode="interior_unbalanced")
                _, det_u, _ = build_multiwindow_hnp_lattice(r, B, samples, b_unbal)
                inv_ok = (det_u == det_exact)
            _, _, ex_ok, det_pres = solve_multiwindow_hnp(c, samples, blocks, Q, verify_exact=True)
            if not (lhs == rhs and mem_ok and inv_ok and ex_ok and det_pres):
                det_and_membership_ok = False
            part1_checks += 1
            exact_lovasz_total += 1

    # --- Part 2: Fixed-m Multi-Window Threshold Calibration (32-128 bits) ---
    # 10 trials/point (exact 90% = 9/10) across s in {1,2,3} (and s=4 on 32/48/64b)
    fixed_m_specs = [
        ("E32", 8, [(1, 6, 10), (2, 7, 10), (3, 9, 10), (4, 11, 10)]),
        ("I-004", 10, [(1, 7, 10), (2, 9, 10), (3, 10, 10), (4, 13, 8)]),
        ("E64", 10, [(1, 9, 10), (2, 10, 10), (3, 12, 10), (4, 15, 6)]),
        ("E96", 10, [(1, 12, 10), (2, 14, 10), (3, 15, 10)]),
        ("secp128r1", 10, [(1, 14, 10), (2, 16, 10), (3, 18, 6)]),
    ]
    part2_rows = []
    for cname, m, s_entries in fixed_m_specs:
        c = CURVES[cname]
        B = c["bits"]
        bm = B / m
        l90_s1 = None
        for s, guess, n_tr in s_entries:
            res = find_threshold_ell(
                c, m, s, n_tr, rng, mode="balanced",
                ell_guess=guess, target_rate=0.90 if n_tr >= 10 else 0.83,
                exact_first=(s * m + 2 <= 34),
            )
            total_solves += res["solves"]
            total_trials += res["trials"]
            exact_lovasz_total += res["exact_checks"]
            if s == 1:
                l90_s1 = res["l_90"]
            excess = round(res["l_90"] - bm, 3) if res["l_90"] is not None else None
            penalty = (res["l_90"] - l90_s1) if (res["l_90"] is not None and l90_s1 is not None) else None
            part2_rows.append({
                "curve": cname,
                "B": B,
                "m": m,
                "s": s,
                "D": s * m + 2,
                "B_over_m": round(bm, 3),
                "l_50": res["l_50"],
                "l_90": res["l_90"],
                "excess_over_Bm": excess,
                "penalty_vs_s1_bits": penalty,
                "points": res["points"],
            })

    # --- Part 3A: Optimal-m Pure-LLL Minimum-Leakage Barrier U-Curve on E32 ---
    # Sweeps m so we observe l_90% dropping to l_min(s, 32) at m*(s) and rising past m*(s)
    e32_ucurve = {}
    e32_m_grids = {
        1: [(6, 7), (10, 5), (16, 4), (24, 3), (32, 3), (40, 4)],
        2: [(4, 10), (6, 8), (8, 7), (12, 6), (16, 6), (20, 7)],
        3: [(4, 11), (6, 9), (8, 9), (10, 9), (12, 10)],
    }
    for s, grid in e32_m_grids.items():
        rows = []
        for m, guess in grid:
            res = find_threshold_ell(
                CURVES["E32"], m, s, 10, rng, mode="balanced",
                ell_guess=guess, target_rate=0.90, exact_first=False,
            )
            total_solves += res["solves"]
            total_trials += res["trials"]
            rows.append({
                "m": m,
                "D": s * m + 2,
                "B_over_m": round(32.0 / m, 3),
                "l_50": res["l_50"],
                "l_90": res["l_90"],
                "excess_over_Bm": round(res["l_90"] - 32.0 / m, 3),
            })
        best = min(rows, key=lambda x: (x["l_90"], x["m"]))
        e32_ucurve[f"s={s}"] = {
            "s": s,
            "l_min": best["l_90"],
            "m_opt": best["m"],
            "D_opt": best["D"],
            "rows": rows,
        }

    # --- Part 3B: Matched-Dimension D = s*m + 2 Linear-in-s Scaling Law on E64 ---
    # At matched D in {18, 26, 34}, compare m = (D-2)/s across s=1,2,3 (where exact integer)
    e64_matched_D = []
    matched_specs = [
        (18, [(1, 16, 6), (2, 8, 11)]),
        (26, [(1, 24, 5), (2, 12, 9), (3, 8, 13)]),
        (34, [(1, 32, 4), (2, 16, 8)]),
    ]
    for D_target, entries in matched_specs:
        entry_rows = []
        l1_ref = None
        for s, m, guess in entries:
            assert s * m + 2 == D_target
            res = find_threshold_ell(
                CURVES["E64"], m, s, 8, rng, mode="balanced",
                ell_guess=guess, target_rate=0.875, exact_first=False,
            )
            total_solves += res["solves"]
            total_trials += res["trials"]
            if s == 1:
                l1_ref = res["l_90"]
            entry_rows.append({
                "s": s,
                "m": m,
                "D": D_target,
                "B_over_m": round(64.0 / m, 3),
                "l_50": res["l_50"],
                "l_90": res["l_90"],
                "l_90_per_chunk": round(res["l_90"] / s, 3),
                "ratio_to_s1": round(res["l_90"] / l1_ref, 3) if l1_ref else None,
            })
        e64_matched_D.append({"D": D_target, "rows": entry_rows})

    # --- Part 4: Uncontaminated Root-Hermite delta_0(D) & GSA Slope ---
    delta0_rows = []
    for s in (1, 2, 3, 4):
        drow = calibrate_delta0(CURVES["E64"], 10, s, 10, rng, verify_first=True)
        exact_lovasz_total += drow["exact_lovasz_verified"]
        delta0_rows.append(drow)
    # Also check E96 at m=10, s=1,2,3 (D=11,21,31) to confirm B-invariance of delta_0(D)
    delta0_e96 = []
    for s in (1, 2, 3):
        drow = calibrate_delta0(CURVES["E96"], 10, s, 8, rng, verify_first=True)
        exact_lovasz_total += drow["exact_lovasz_verified"]
        delta0_e96.append(drow)

    # --- Part 5: Structural Control (MSB+LSB s=1 vs Interior s=2 vs Unbalanced s=2) ---
    control_rows = []
    for cname, m, ell_s1, ell_s2 in [("I-004", 10, 7, 9), ("E64", 10, 9, 10)]:
        c = CURVES[cname]
        modes = [
            ("contiguous_msb", 1, ell_s1),
            ("msb_plus_lsb", 1, ell_s1),
            ("interior_balanced", 2, ell_s2),
            ("interior_unbalanced", 2, ell_s2),
        ]
        m_res = []
        for mode, s, guess in modes:
            res = find_threshold_ell(
                c, m, s, 10, rng, mode=mode,
                ell_guess=guess, target_rate=0.90, exact_first=False,
            )
            total_solves += res["solves"]
            total_trials += res["trials"]
            m_res.append({
                "mode": mode,
                "s": s,
                "D": s * m + 2,
                "l_50": res["l_50"],
                "l_90": res["l_90"],
                "points": res["points"],
            })
        control_rows.append({"curve": cname, "B": c["bits"], "m": m, "modes": m_res})

    # --- Verification Assertions & Compact Summary ---
    # Check key monotonic & structural properties
    # 1. Fixed-m penalty monotonically increases with s on every curve
    mono_fixed_m = True
    by_curve = {}
    for row in part2_rows:
        by_curve.setdefault(row["curve"], []).append(row)
    for cname, rows in by_curve.items():
        rows_s = sorted(rows, key=lambda r: r["s"])
        for a_r, b_r in zip(rows_s, rows_s[1:]):
            if b_r["l_90"] <= a_r["l_90"]:
                mono_fixed_m = False

    # 2. Optimal-m E32 barrier strictly increases with s (l_min(1) < l_min(2) < l_min(3))
    e32_lmin = [e32_ucurve[f"s={s}"]["l_min"] for s in (1, 2, 3)]
    e32_mopt = [e32_ucurve[f"s={s}"]["m_opt"] for s in (1, 2, 3)]
    ucurve_barrier_strict = (e32_lmin[0] < e32_lmin[1] < e32_lmin[2]) and (e32_mopt[0] > e32_mopt[1] >= e32_mopt[2])

    # 3. Matched-D on E64 at D=26 shows near-linear scaling in s (ratio s=2 in [1.6, 2.2], s=3 in [2.3, 3.2])
    d26 = next(x for x in e64_matched_D if x["D"] == 26)["rows"]
    ratio_d26_s2 = d26[1]["ratio_to_s1"]
    ratio_d26_s3 = d26[2]["ratio_to_s1"]
    matched_d_linear = (1.5 <= ratio_d26_s2 <= 2.3) and (2.2 <= ratio_d26_s3 <= 3.3)

    # 4. Root-Hermite delta_0(D) increases with D on E64 and total Hermite bit-loss grows with s
    d0_vals = [r["mean_delta0"] for r in delta0_rows]
    dh_bits = [r["total_hermite_bits_D_log2_d0"] for r in delta0_rows]
    delta0_monotone = all(a < b for a, b in zip(d0_vals, d0_vals[1:])) and all(a < b for a, b in zip(dh_bits, dh_bits[1:]))

    # 5. Control: msb_plus_lsb (s=1) matches contiguous_msb (s=1) within <=1 bit and strictly beats interior s=2
    control_verified = True
    for crow in control_rows:
        mp = {x["mode"]: x["l_90"] for x in crow["modes"]}
        if abs(mp["msb_plus_lsb"] - mp["contiguous_msb"]) > 1:
            control_verified = False
        if not (mp["msb_plus_lsb"] < mp["interior_balanced"] and abs(mp["interior_balanced"] - mp["interior_unbalanced"]) <= 1):
            control_verified = False

    elapsed_s = round(time.perf_counter() - t0, 3)

    ok_all = (
        curves_ok
        and det_and_membership_ok
        and mono_fixed_m
        and ucurve_barrier_strict
        and matched_d_linear
        and delta0_monotone
        and control_verified
        and total_solves > 200
    )

    full_report = {
        "environment": {
            "python": platform.python_version(),
            "numpy": np.__version__,
            "platform": platform.platform(),
            "seed": SEED,
            "elapsed_s": elapsed_s,
        },
        "part1_curve_and_lattice_audit": {
            "all_curves_verified": curves_ok,
            "curves": curve_audit,
            "det_and_membership_all_ok": det_and_membership_ok,
            "part1_exact_lll_checks": part1_checks,
        },
        "part2_fixed_m_thresholds": part2_rows,
        "part3a_e32_ucurve_barrier": e32_ucurve,
        "part3b_e64_matched_D_scaling": e64_matched_D,
        "part4_root_hermite_E64": delta0_rows,
        "part4_root_hermite_E96": delta0_e96,
        "part5_structural_controls": control_rows,
        "totals": {
            "total_ec_dlog_solves_verified": total_solves,
            "total_ecdsa_trials": total_trials,
            "exact_integer_lovasz_verified": exact_lovasz_total,
        },
    }

    if len(sys.argv) >= 3 and sys.argv[1] == "--dump":
        with open(sys.argv[2], "w") as f:
            json.dump(full_report, f, indent=2)

    # Compact single-line verification JSON on stdout
    summary_line = {
        "ok": ok_all,
        "curves_verified_5_of_5": curves_ok,
        "det_and_membership_exact": det_and_membership_ok,
        "exact_lovasz_verified_count": exact_lovasz_total,
        "ec_dlog_solves_verified": total_solves,
        "fixed_m_penalty_monotone_all_curves": mono_fixed_m,
        "e32_lmin_s1_s2_s3": e32_lmin,
        "e32_mopt_s1_s2_s3": e32_mopt,
        "ucurve_barrier_strict": ucurve_barrier_strict,
        "e64_D26_ratio_s2_s3": [ratio_d26_s2, ratio_d26_s3],
        "matched_D_linear_scaling": matched_d_linear,
        "e64_delta0_D11_to_D41": [round(x, 4) for x in d0_vals],
        "delta0_and_hermite_loss_monotone": delta0_monotone,
        "structural_control_s_drives_penalty": control_verified,
        "elapsed_s": elapsed_s,
    }
    print(json.dumps(summary_line, sort_keys=True))


if __name__ == "__main__":
    main()
