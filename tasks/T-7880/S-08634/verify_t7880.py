#!/usr/bin/env python3
"""Pure-stdlib deterministic benchmark for T-7880 (J0-Twisted-Hessian.3 / R905).

Benchmarks unified twisted-Hessian (U^3 + V^3 + a*W^3 = 0) vs. short Weierstrass
(y^2 = x^3 + b, b = -432*a^2) arithmetic and G6-canonical Pollard-rho across
3 inline certified 22-bit ordinary j = 0 curves of exact order 3*r (r prime):
  1. Certifies all 3 curves inline (primality of p and r, a non-cube mod p so
     unified twisted-Hessian addition is 100% complete, b = -432*a^2 mod p,
     omega^2+omega+1=0 mod p, lam^2+lam+1=0 mod r, [r]G=O, phi(G)=[lam]G,
     and Hasse-interval uniqueness of 3*r).
  2. Solves 20 deterministic prime-subgroup ECDLP instances Q = [k]G per curve
     (60/60 total) using G6-canonical Pollard-rho directly in unified
     twisted-Hessian coordinates (10M + 1m_a mixed unified addition, 0 branches),
     and solves the same 60/60 instances in short Weierstrass coordinates.
  3. Verifies 60/60 exact scalar recovery [k]G = Q in both models, compares
     mean steps against sqrt(pi * r / 12) = sqrt(pi * (r/6) / 2), and reports
     exact field-multiplication counts per step in flat timing-free ECDLP_RESULT_JSON.
"""
import json
import math
import random

# 3 inline certified 22-bit ordinary j = 0 curves with #E(F_p) = 3 * r (r prime)
# and non-cube a (guaranteeing complete 12M + 1m_a unified twisted-Hessian addition)
CURVES = [
    {
        "name": "c1",
        "p": 4194277,
        "a": 7,
        "b": 4173109,
        "r": 1399201,
        "omega": 1661311,
        "lam": 1265462,
        "GW": (3959416, 567474),
        "GH": (1783891, 3142658, 1),
    },
    {
        "name": "c2",
        "p": 4194247,
        "a": 3,
        "b": 4190359,
        "r": 1399441,
        "omega": 701957,
        "lam": 802181,
        "GW": (409233, 1231918),
        "GH": (2504022, 1952867, 1),
    },
    {
        "name": "c3",
        "p": 4194187,
        "a": 4,
        "b": 4187275,
        "r": 1398559,
        "omega": 1856256,
        "lam": 1001782,
        "GW": (3947795, 3424271),
        "GH": (2131535, 479295, 1),
    },
]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


# --- Short Weierstrass E: y^2 = x^3 + b arithmetic ---
def w_add_aff(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def w_mul_aff(k: int, P, p: int):
    res = None
    cur = P
    while k > 0:
        if k & 1:
            res = w_add_aff(res, cur, p)
        cur = w_add_aff(cur, cur, p)
        k >>= 1
    return res


# --- Unified Twisted-Hessian U^3 + V^3 + a*W^3 = 0 arithmetic ---
def h_add_unified(P1, P2, a: int, p: int):
    """Complete 12M + 1m_a unified twisted-Hessian addition (handles P1=P2, O, -P)."""
    U1, V1, W1 = P1
    U2, V2, W2 = P2
    A = (U1 * U2) % p
    B = (V1 * V2) % p
    C = (W1 * W2) % p
    D = (V1 * W2) % p
    E = (U1 * V2) % p
    F = (W1 * U2) % p
    aC = (a * C) % p
    return (
        (D * aC - A * E) % p,
        (E * B - F * aC) % p,
        (F * A - D * B) % p,
    )


def h_add_mixed(P1, P2_norm, a: int, p: int):
    """Complete 10M + 1m_a mixed unified twisted-Hessian addition (P2 has W2 = 1)."""
    U1, V1, W1 = P1
    U2, V2, _ = P2_norm
    A = (U1 * U2) % p
    B = (V1 * V2) % p
    E = (U1 * V2) % p
    F = (W1 * U2) % p
    aW1 = (a * W1) % p
    return (
        (V1 * aW1 - A * E) % p,
        (E * B - F * aW1) % p,
        (F * A - V1 * B) % p,
    )


def h_norm(P, p: int):
    """Normalize projective twisted-Hessian point to W = 1 (or O = (1, -1, 0))."""
    U, V, W = P
    if W == 0:
        if U == 0:
            return (0, 1, 0)
        invU = pow(U, -1, p)
        return (1, (V * invU) % p, 0)
    invW = pow(W, -1, p)
    return ((U * invW) % p, (V * invW) % p, 1)


def h_proj_eq(P1, P2, p: int) -> bool:
    u1, v1, w1 = P1
    u2, v2, w2 = P2
    return (
        (u1 * v2 - v1 * u2) % p == 0
        and (u1 * w2 - w1 * u2) % p == 0
        and (v1 * w2 - w1 * v2) % p == 0
        and (u1 or v1 or w1)
        and (u2 or v2 or w2)
    )


def h_mul(k: int, P, a: int, p: int):
    res = (1, p - 1, 0)  # Neutral element O = (1, -1, 0)
    cur = P
    while k > 0:
        if k & 1:
            res = h_add_unified(res, cur, a, p)
        cur = h_add_unified(cur, cur, a, p)
        k >>= 1
    return res


def h_to_weierstrass_aff(P, a: int, p: int):
    U, V, W = P
    Z = (U + V) % p
    if Z == 0:
        return None
    invZ = pow(Z, -1, p)
    X = (-12 * a * W * invZ) % p
    Y = (36 * a * (U - V) * invZ) % p
    return (X, Y)


def certify_curve(cfg: dict) -> bool:
    p, a, b, r = cfg["p"], cfg["a"], cfg["b"], cfg["r"]
    w, lam = cfg["omega"], cfg["lam"]
    GW, GH = cfg["GW"], cfg["GH"]
    if p.bit_length() != 22 or p % 3 != 1:
        return False
    if not (is_prime(p) and is_prime(r)):
        return False
    if pow(a, (p - 1) // 3, p) == 1:  # Must be non-cube for complete unified law
        return False
    if b != (-432 * a * a) % p:
        return False
    if (w * w + w + 1) % p != 0 or w == 1:
        return False
    if (lam * lam + lam + 1) % r != 0 or lam == 1:
        return False
    # Hasse interval check for order N = 3*r
    N = 3 * r
    lo = p + 1 - 2 * math.isqrt(p)
    hi = p + 1 + 2 * math.isqrt(p)
    if not (lo <= N <= hi):
        return False
    # Check GW on Weierstrass, GH on twisted Hessian, birational agreement, [r]G=O, phi(G)=[lam]G
    if (GW[1] * GW[1] - (pow(GW[0], 3, p) + b)) % p != 0:
        return False
    if (pow(GH[0], 3, p) + pow(GH[1], 3, p) + a * pow(GH[2], 3, p)) % p != 0:
        return False
    if h_to_weierstrass_aff(GH, a, p) != GW:
        return False
    if w_mul_aff(r, GW, p) is not None:
        return False
    O_H = (1, p - 1, 0)
    if not h_proj_eq(h_mul(r, GH, a, p), O_H, p):
        return False
    # Check CM eigenrelation phi(GH) = (U, V, omega*W) == [lam]GH
    phi_GH = (GH[0], GH[1], (w * GH[2]) % p)
    if not h_proj_eq(phi_GH, h_mul(lam, GH, a, p), p):
        return False
    if w_mul_aff(lam, GW, p) != ((w * GW[0]) % p, GW[1]):
        return False
    return True


def h_g6_canonical_key_and_eigen(P_norm, w: int, w2: int, lam: int, lam2: int, p: int, r: int):
    """Given normalized twisted-Hessian point (u, v, 1) in <G>, compute the unique
    G6-canonical representative among {+-phi^j(P)} and its exact eigenvalue e in Z/rZ
    such that P_canon = [e]P.
    Recall:
      -P = (v, u, 1)            -> e = -1
      phi(P) = (u, v, w) ~ (w^2 u, w^2 v, 1) -> e = lam
      phi^2(P) = (u, v, w^2) ~ (w u, w v, 1) -> e = lam^2
    """
    u, v, _ = P_norm
    wu, wv = (w * u) % p, (w * v) % p
    w2u, w2v = (w2 * u) % p, (w2 * v) % p
    cands = (
        ((u, v), 1),
        ((v, u), r - 1),
        ((w2u, w2v), lam),
        ((w2v, w2u), r - lam),
        ((wu, wv), lam2),
        ((wv, wu), r - lam2),
    )
    best_pt = cands[0][0]
    best_e = cands[0][1]
    for pt, e in cands[1:]:
        if pt < best_pt:
            best_pt = pt
            best_e = e
    return best_pt, best_e


def solve_hessian_g6_rho(cfg: dict, Q_H, seed: int):
    """G6-canonical Pollard-rho directly in unified twisted-Hessian coordinates.
    Uses 16-way Montgomery-batched W-normalization + 10M + 1m_a mixed unified additions.
    Returns (recovered_k, total_steps, total_field_muls)."""
    p, a, r = cfg["p"], cfg["a"], cfg["r"]
    w = cfg["omega"]
    w2 = (w * w) % p
    lam = cfg["lam"]
    lam2 = (lam * lam) % r
    GH = cfg["GH"]
    n_branches = 20
    B = 16  # 16 simultaneous walks sharing 1 Montgomery batch inversion for W-normalization

    rng = random.Random(seed)
    ca = [rng.randrange(1, r) for _ in range(n_branches)]
    cb = [rng.randrange(1, r) for _ in range(n_branches)]
    jumps = [
        h_norm(h_add_unified(h_mul(ca[i], GH, a, p), h_mul(cb[i], Q_H, a, p), a, p), p)
        for i in range(n_branches)
    ]

    # Initialize B independent walks in <G>
    walks_P = []
    walks_a = []
    walks_b = []
    seen = {}
    for _ in range(B):
        a0 = rng.randrange(r)
        b0 = rng.randrange(1, r)
        P0 = h_norm(h_add_unified(h_mul(a0, GH, a, p), h_mul(b0, Q_H, a, p), a, p), p)
        walks_P.append(P0)
        walks_a.append(a0)
        walks_b.append(b0)
        if P0[2] != 0:
            key, e = h_g6_canonical_key_and_eigen(P0, w, w2, lam, lam2, p, r)
            ea, eb = (e * a0) % r, (e * b0) % r
            seen[key] = (ea, eb)

    total_steps = 0
    total_muls = 0
    prefs = [0] * B
    ws = [0] * B
    nz_idx = [0] * B

    while True:
        # 1. Advance all B walks by 1 unified mixed twisted-Hessian addition (10M + 1m_a)
        k_nz = 0
        for i in range(B):
            Pi = walks_P[i]
            idx = Pi[0] % n_branches
            P_next = h_add_mixed(Pi, jumps[idx], a, p)
            walks_P[i] = P_next
            walks_a[i] = (walks_a[i] + ca[idx]) % r
            walks_b[i] = (walks_b[i] + cb[idx]) % r
            if P_next[2] != 0:
                ws[k_nz] = P_next[2]
                nz_idx[k_nz] = i
                k_nz += 1
        total_steps += B
        # Exact field muls for B unified mixed additions (10M + 1m_a = 11 muls/step)
        total_muls += 11 * B

        # 2. Montgomery batch-invert W coordinates (3*(k_nz-1) + 2*k_nz muls, 1 inv)
        if k_nz > 0:
            prefs[0] = ws[0]
            for j in range(1, k_nz):
                prefs[j] = (prefs[j - 1] * ws[j]) % p
            inv_acc = pow(prefs[k_nz - 1], -1, p)
            total_muls += 3 * (k_nz - 1) + 2 * k_nz
            for j in range(k_nz - 1, -1, -1):
                invW = inv_acc if j == 0 else (inv_acc * prefs[j - 1]) % p
                inv_acc = (inv_acc * ws[j]) % p
                wi = nz_idx[j]
                U, V, _ = walks_P[wi]
                P_n = ((U * invW) % p, (V * invW) % p, 1)
                walks_P[wi] = P_n

                key, e = h_g6_canonical_key_and_eigen(P_n, w, w2, lam, lam2, p, r)
                ea = (e * walks_a[wi]) % r
                eb = (e * walks_b[wi]) % r
                prev = seen.get(key)
                if prev is not None:
                    pa, pb = prev
                    if pb != eb:
                        k = ((ea - pa) * pow((pb - eb) % r, -1, r)) % r
                        if h_proj_eq(h_mul(k, GH, a, p), Q_H, p):
                            return k, total_steps, total_muls
                else:
                    seen[key] = (ea, eb)


def w_g6_canonical_key_and_eigen(pt, w: int, w2: int, lam: int, lam2: int, p: int, r: int):
    """Exact G6-canonical representative (min(x, w*x, w^2*x), min(y, -y)) on y^2 = x^3 + b."""
    x, y = pt
    wx, w2x = (w * x) % p, (w2 * x) % p
    ny = (p - y) % p
    if x <= wx and x <= w2x:
        bx, ex = x, 1
    elif wx <= w2x:
        bx, ex = wx, lam
    else:
        bx, ex = w2x, lam2
    if y <= ny:
        by, ey = y, 1
    else:
        by, ey = ny, r - 1
    return (bx, by), (ex * ey) % r


def solve_weierstrass_g6_rho(cfg: dict, Q_W, seed: int):
    """Matched G6-canonical Pollard-rho in short Weierstrass affine coordinates
    with 16-way Montgomery batch inversion (3M affine add + 3M batch-inv overhead = 6M/step).
    Returns (recovered_k, total_steps, total_field_muls)."""
    p, r = cfg["p"], cfg["r"]
    w = cfg["omega"]
    w2 = (w * w) % p
    lam = cfg["lam"]
    lam2 = (lam * lam) % r
    GW = cfg["GW"]
    n_branches = 20
    B = 16

    rng = random.Random(seed)
    ca = [rng.randrange(1, r) for _ in range(n_branches)]
    cb = [rng.randrange(1, r) for _ in range(n_branches)]
    jumps = [w_add_aff(w_mul_aff(ca[i], GW, p), w_mul_aff(cb[i], Q_W, p), p) for i in range(n_branches)]

    walks_P = []
    walks_a = []
    walks_b = []
    seen = {}
    for _ in range(B):
        a0 = rng.randrange(r)
        b0 = rng.randrange(1, r)
        P0 = w_add_aff(w_mul_aff(a0, GW, p), w_mul_aff(b0, Q_W, p), p)
        walks_P.append(P0)
        walks_a.append(a0)
        walks_b.append(b0)
        if P0 is not None:
            key, e = w_g6_canonical_key_and_eigen(P0, w, w2, lam, lam2, p, r)
            seen[key] = ((e * a0) % r, (e * b0) % r)

    total_steps = 0
    total_muls = 0
    prefs = [0] * B
    diffs = [0] * B
    norm_idx = [0] * B
    b_idx = [0] * B

    while True:
        k_norm = 0
        for i in range(B):
            Pi = walks_P[i]
            idx = 0 if Pi is None else (Pi[0] % n_branches)
            b_idx[i] = idx
            Ji = jumps[idx]
            if Pi is not None and Ji is not None and Pi[0] != Ji[0]:
                diffs[k_norm] = (Ji[0] - Pi[0]) % p
                norm_idx[k_norm] = i
                k_norm += 1

        if k_norm > 0:
            prefs[0] = diffs[0]
            for j in range(1, k_norm):
                prefs[j] = (prefs[j - 1] * diffs[j]) % p
            inv_acc = pow(prefs[k_norm - 1], -1, p)
            total_muls += 3 * (k_norm - 1) + 3 * k_norm
            for j in range(k_norm - 1, -1, -1):
                inv_d = inv_acc if j == 0 else (inv_acc * prefs[j - 1]) % p
                inv_acc = (inv_acc * diffs[j]) % p
                wi = norm_idx[j]
                x1, y1 = walks_P[wi]
                rx, ry = jumps[b_idx[wi]]
                slope = ((ry - y1) * inv_d) % p
                x3 = (slope * slope - x1 - rx) % p
                y3 = (slope * (x1 - x3) - y1) % p
                walks_P[wi] = (x3, y3)

        if k_norm < B:
            nset = set(norm_idx[:k_norm])
            for i in range(B):
                if i not in nset:
                    walks_P[i] = w_add_aff(walks_P[i], jumps[b_idx[i]], p)
                    total_muls += 3

        total_steps += B
        for i in range(B):
            idx = b_idx[i]
            walks_a[i] = (walks_a[i] + ca[idx]) % r
            walks_b[i] = (walks_b[i] + cb[idx]) % r
            Pi = walks_P[i]
            if Pi is not None:
                key, e = w_g6_canonical_key_and_eigen(Pi, w, w2, lam, lam2, p, r)
                ea = (e * walks_a[i]) % r
                eb = (e * walks_b[i]) % r
                prev = seen.get(key)
                if prev is not None:
                    pa, pb = prev
                    if pb != eb:
                        k = ((ea - pa) * pow((pb - eb) % r, -1, r)) % r
                        if w_mul_aff(k, GW, p) == Q_W:
                            return k, total_steps, total_muls
                else:
                    seen[key] = (ea, eb)


def main() -> None:
    n_inst = 20
    violations = 0
    hess_solved = 0
    weier_solved = 0
    hess_ratios = []
    weier_ratios = []
    hess_muls_step_list = []
    weier_muls_step_list = []

    out = {
        "ok": True,
        "violations": 0,
        "curves_tested": len(CURVES),
        "instances_per_curve": n_inst,
        "hessian_solved": 0,
        "weierstrass_solved": 0,
        "hessian_unified_general_muls": 13,  # 12M + 1m_a
        "hessian_unified_mixed_muls": 11,    # 10M + 1m_a
        "weierstrass_jacobian_mixed_muls": 11,  # 8M + 3S
        "weierstrass_rcb_complete_muls": 14,    # 12M + 2m_{3b}
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }

    for cidx, cfg in enumerate(CURVES):
        name = cfg["name"]
        p, a, r = cfg["p"], cfg["a"], cfg["r"]
        if not certify_curve(cfg):
            violations += 1
            continue

        bday_g6 = math.sqrt(math.pi * r / 12.0)
        rng = random.Random(788000 + cidx)
        secrets = [rng.randrange(2, r - 1) for _ in range(n_inst)]

        h_steps_sum = 0
        h_muls_sum = 0
        w_steps_sum = 0
        w_muls_sum = 0

        for tidx, k_true in enumerate(secrets):
            Q_H = h_norm(h_mul(k_true, cfg["GH"], a, p), p)
            Q_W = w_mul_aff(k_true, cfg["GW"], p)
            if h_to_weierstrass_aff(Q_H, a, p) != Q_W:
                violations += 1
                continue

            trial_seed = 7880000 + cidx * 100 + tidx
            k_h, st_h, mu_h = solve_hessian_g6_rho(cfg, Q_H, trial_seed)
            if k_h == k_true and h_proj_eq(h_mul(k_h, cfg["GH"], a, p), Q_H, p) and w_mul_aff(k_h, cfg["GW"], p) == Q_W:
                hess_solved += 1
            else:
                violations += 1
            h_steps_sum += st_h
            h_muls_sum += mu_h

            k_w, st_w, mu_w = solve_weierstrass_g6_rho(cfg, Q_W, trial_seed)
            if k_w == k_true and w_mul_aff(k_w, cfg["GW"], p) == Q_W:
                weier_solved += 1
            else:
                violations += 1
            w_steps_sum += st_w
            w_muls_sum += mu_w

        h_mean = h_steps_sum / n_inst
        w_mean = w_steps_sum / n_inst
        h_ratio = h_mean / bday_g6
        w_ratio = w_mean / bday_g6
        h_mps = h_muls_sum / h_steps_sum
        w_mps = w_muls_sum / w_steps_sum
        hess_ratios.append(h_ratio)
        weier_ratios.append(w_ratio)
        hess_muls_step_list.append(h_mps)
        weier_muls_step_list.append(w_mps)

        out[f"{name}_p"] = p
        out[f"{name}_a"] = a
        out[f"{name}_r"] = r
        out[f"{name}_sqrt_pi_r_12"] = round(bday_g6, 2)
        out[f"{name}_hess_mean_steps"] = round(h_mean, 2)
        out[f"{name}_hess_steps_over_bday_g6"] = round(h_ratio, 4)
        out[f"{name}_hess_muls_per_step"] = round(h_mps, 4)
        out[f"{name}_weier_mean_steps"] = round(w_mean, 2)
        out[f"{name}_weier_steps_over_bday_g6"] = round(w_ratio, 4)
        out[f"{name}_weier_muls_per_step"] = round(w_mps, 4)
        out[f"{name}_hess_over_weier_steps"] = round(h_mean / w_mean, 4)

    mean_h_ratio = sum(hess_ratios) / len(hess_ratios)
    mean_w_ratio = sum(weier_ratios) / len(weier_ratios)
    out["hessian_solved"] = hess_solved
    out["weierstrass_solved"] = weier_solved
    out["overall_hess_steps_over_bday_g6"] = round(mean_h_ratio, 4)
    out["overall_weier_steps_over_bday_g6"] = round(mean_w_ratio, 4)
    out["overall_hess_over_weier_steps"] = round(mean_h_ratio / mean_w_ratio, 4)
    out["mean_hess_muls_per_step"] = round(sum(hess_muls_step_list) / len(hess_muls_step_list), 4)
    out["mean_weier_muls_per_step"] = round(sum(weier_muls_step_list) / len(weier_muls_step_list), 4)
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and hess_solved == len(CURVES) * n_inst
        and weier_solved == len(CURVES) * n_inst
    )

    print(
        f"T-7880 Unified Twisted-Hessian vs Weierstrass G6-rho (3 x 22-bit order-3r curves): "
        f"hess={hess_solved}/60 (mean/sqrt(pi*r/12)={mean_h_ratio:.4f}, "
        f"{out['mean_hess_muls_per_step']:.2f} M/step), "
        f"weier={weier_solved}/60 (mean/sqrt(pi*r/12)={mean_w_ratio:.4f}, "
        f"{out['mean_weier_muls_per_step']:.2f} M/step), "
        f"hess/weier steps={out['overall_hess_over_weier_steps']:.4f}, violations={violations}."
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
