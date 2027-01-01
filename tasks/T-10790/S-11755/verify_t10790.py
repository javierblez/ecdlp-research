#!/usr/bin/env python3
"""
T-10790 verification script.

Tests inversion-symmetric low-x subsets A_p on six certified prime-order curves
E_p: y^2 = x^3 + x + b_p over F_p against matched random inversion-symmetric
controls. Certifies:
  * #E_p(F_p) == r_p (exact point count by enumeration),
  * P_p = lexicographically smallest affine point is a generator of order r_p,
  * exact discrete logs for all 2 m_p points of A_p,
  * Parseval, exact Fourier 3-AP identity, and Roth Fourier-uniformity bound
    on all 246 subsets (6 curve sets + 240 controls), tolerance 1e-6,
  * per-curve z-scores and Stouffer pooled scores for Lambda_3 and Phi.

Pure Python + numpy. Deterministic. Self-contained.
"""

import json
import math
import random

import numpy as np

CURVES = [
    (1009, 14, 1013),
    (1511, 22, 1571),
    (2003, 20, 2083),
    (2503, 97, 2477),
    (3001, 31, 3067),
    (4001, 27, 4019),
]
A_COEF = 1
C_CONTROLS = 40
SEED_BASE = 20270101
TOL = 1e-6


def sqrt_table(p):
    """Smallest nonnegative y with y^2 = q mod p for each quadratic residue q."""
    tab = {}
    for y in range(0, (p - 1) // 2 + 1):
        q = (y * y) % p
        if q not in tab:
            tab[q] = y
    return tab


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = (3 * x1 * x1 + a) * pow(2 * y1 % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def certify_curve(p, b, r):
    a = A_COEF
    # nonsingularity
    disc = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
    assert disc != 0, "singular curve"
    tab = sqrt_table(p)
    # exact point count by enumeration of affine points + identity
    n_aff = 0
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        if rhs == 0:
            n_aff += 1
        elif rhs in tab:
            n_aff += 2
    order = n_aff + 1
    assert order == r, f"#E={order} != r={r}"

    # lexicographically smallest affine point: minimize x then y
    P = None
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        if rhs in tab:
            P = (x, tab[rhs])
            break
    assert P is not None
    # verify P on curve
    x0, y0 = P
    assert (y0 * y0 - (pow(x0, 3, p) + a * x0 + b)) % p == 0
    # walk multiples to certify order r and collect dlogs by x
    cur = None
    x_to_pts = {}
    for k in range(r):
        if cur is not None:
            cx, cy = cur
            assert (cy * cy - (pow(cx, 3, p) + a * cx + b)) % p == 0
            x_to_pts.setdefault(cx, []).append((k, cy))
        cur = ec_add(cur, P, p, a)
    assert cur is None, "P order does not divide r"
    assert len(x_to_pts) == (r - 1) // 2, "generator did not reach all points"
    # every affine x has exactly the pair {k, r-k}
    for cx, lst in x_to_pts.items():
        assert len(lst) == 2
        (k1, y1), (k2, y2) = lst
        assert k1 + k2 == r
        assert (y1 + y2) % p == 0

    m = math.isqrt(r)
    xs = sorted(x_to_pts.keys())
    assert len(xs) >= m
    S_plus = []
    for cx in xs[:m]:
        k = x_to_pts[cx][0][0]
        assert k != 0 and k != r - k
        S_plus.append(k % r)
    # verify dlogs by re-checking [k]P has x = cx with y != 0
    S_plus_sorted = sorted(S_plus)
    A = sorted(set(S_plus_sorted) | {(r - k) % r for k in S_plus_sorted})
    assert len(A) == 2 * m
    assert 0 not in A
    # direct independent check of discrete logs for all points of A
    mult_table = {}
    cur = None
    for k in range(r):
        if cur is not None:
            mult_table[k] = cur
        cur = ec_add(cur, P, p, a)
    for k in S_plus_sorted:
        pt = mult_table[k]
        assert pt[0] in xs[:m] and pt[1] != 0
    return {
        "p": p, "b": b, "r": r, "m": m, "order": order,
        "P": [P[0], P[1]], "A": A, "S_plus": S_plus_sorted,
    }


def fourier_half(S_plus, r):
    """Return (M, Phi) where M[t-1] = hat(1_S)(t) for t=1..(r-1)//2."""
    half = (r - 1) // 2
    t = np.arange(1, half + 1, dtype=np.int64)
    acc = np.zeros(half, dtype=np.float64)
    for a in S_plus:
        acc += 2.0 * np.cos(2.0 * math.pi * (a * t) / r)
    return acc


def lambda3_exact(A, r):
    """Exact Lambda_3 = #{(a1,a2,a3) in S^3 : a1+a2 = 2 a3 mod r}."""
    inA = bytearray(r)
    for a in A:
        inA[a] = 1
    inv2 = (r + 1) // 2
    count = 0
    for a in A:
        for b in A:
            c = ((a + b) * inv2) % r
            if inA[c]:
                count += 1
    return count


def evaluate(S_plus, r, want_exact=True):
    S = sorted(set(S_plus) | {(r - a) % r for a in S_plus})
    assert len(S) == 2 * len(S_plus)
    size = len(S)
    assert size == 2 * len(S_plus)
    half = fourier_half(S_plus, r)
    # Parseval: hat(0)^2 + 2 * sum_{t=1}^{(r-1)/2} hat(t)^2 = r * |S|
    parseval_lhs = float(size) ** 2 + 2.0 * float(np.sum(half * half))
    parseval_rhs = r * size
    parseval_err = abs(parseval_lhs - parseval_rhs)

    # Fourier 3-AP identity: Lambda3 = (1/r) * (hat(0)^3 + 2*sum_t hat(t)^2 hat(2t))
    # 2t mod r: if 2t <= (r-1)/2 use half[2t-1], else use half[r-2t-1] by evenness
    idx = np.arange(1, half.size + 1, dtype=np.int64)
    two_t = (2 * idx) % r
    # map nonzero class u to min(u, r-u) in 1..(r-1)/2
    canon = np.minimum(two_t, r - two_t)
    hat_2t = half[canon - 1]
    lambda_fourier = (float(size) ** 3 + 2.0 * float(np.sum(half * half * hat_2t))) / r

    Phi = float(np.max(np.abs(half))) if half.size else 0.0
    if want_exact:
        lam_exact = lambda3_exact(S, r)
    else:
        lam_exact = None
    lam_for_ident = float(lam_exact) if lam_exact is not None else lambda_fourier
    fourier_err = abs(lambda_fourier - lam_for_ident)

    roth_lhs = abs(lam_for_ident - (size ** 3) / r)
    roth_rhs = Phi * (size - (size ** 2) / r)
    roth_viol = roth_lhs > roth_rhs + TOL
    return {
        "size": size,
        "Lambda3_exact": lam_exact,
        "Lambda3_fourier": lambda_fourier,
        "Phi": Phi,
        "parseval_err": parseval_err,
        "fourier_err": fourier_err,
        "roth_lhs": roth_lhs,
        "roth_rhs": roth_rhs,
        "roth_viol": bool(roth_viol),
    }


def generate_controls(r, m, p):
    half = (r - 1) // 2
    rng = random.Random(SEED_BASE + p)
    controls = []
    pool = list(range(1, half + 1))
    for _ in range(C_CONTROLS):
        controls.append(sorted(rng.sample(pool, m)))
    return controls


def main():
    out = {
        "ok": False,
        "curves": [],
        "n_subsets": 0,
        "parseval_violations": 0,
        "fourier_violations": 0,
        "roth_violations": 0,
        "max_parseval_err": 0.0,
        "max_fourier_err": 0.0,
        "max_roth_margin": -1e18,
        "per_curve": [],
        "z_Lambda3": [],
        "z_Phi": [],
    }
    all_pass = True
    for (p, b, r) in CURVES:
        cert = certify_curve(p, b, r)
        m = cert["m"]
        S_plus = cert["S_plus"]
        controls = generate_controls(r, m, p)
        # curve set
        ev = evaluate(S_plus, r, want_exact=True)
        # controls: exact Lambda3 via pair counting for all 40 as well (fast)
        ctrl_evs = [evaluate(c, r, want_exact=True) for c in controls]
        subsets = [ev] + ctrl_evs
        out["n_subsets"] += len(subsets)
        for e in subsets:
            if e["parseval_err"] > TOL:
                out["parseval_violations"] += 1
            if e["fourier_err"] > TOL:
                out["fourier_violations"] += 1
            if e["roth_viol"]:
                out["roth_violations"] += 1
            out["max_parseval_err"] = max(out["max_parseval_err"], e["parseval_err"])
            out["max_fourier_err"] = max(out["max_fourier_err"], e["fourier_err"])
            margin = e["roth_rhs"] - e["roth_lhs"]
            out["max_roth_margin"] = max(out["max_roth_margin"], -margin)

        lams = [e["Lambda3_exact"] for e in ctrl_evs]
        phis = [e["Phi"] for e in ctrl_evs]
        lam_mean = sum(lams) / len(lams)
        lam_sd = math.sqrt(sum((x - lam_mean) ** 2 for x in lams) / (len(lams) - 1)) if len(lams) > 1 else 0.0
        phi_mean = sum(phis) / len(phis)
        phi_sd = math.sqrt(sum((x - phi_mean) ** 2 for x in phis) / (len(phis) - 1)) if len(phis) > 1 else 0.0
        if lam_sd == 0:
            lam_sd = 0.0
        if phi_sd == 0:
            phi_sd = 0.0
        z_lam = (ev["Lambda3_exact"] - lam_mean) / lam_sd if lam_sd > 0 else 0.0
        z_phi = (ev["Phi"] - phi_mean) / phi_sd if phi_sd > 0 else 0.0
        out["z_Lambda3"].append(z_lam)
        out["z_Phi"].append(z_phi)
        out["per_curve"].append({
            "p": p, "b": b, "r": r, "m": m,
            "order": cert["order"],
            "P": cert["P"],
            "Lambda3_curve": ev["Lambda3_exact"],
            "Phi_curve": ev["Phi"],
            "Lambda3_ctrl_mean": lam_mean,
            "Lambda3_ctrl_sd": lam_sd,
            "Phi_ctrl_mean": phi_mean,
            "Phi_ctrl_sd": phi_sd,
            "z_Lambda3": z_lam,
            "z_Phi": z_phi,
            "parseval_err_curve": ev["parseval_err"],
            "fourier_err_curve": ev["fourier_err"],
            "roth_margin_curve": ev["roth_rhs"] - ev["roth_lhs"],
        })
        out["curves"].append({
            "p": p, "b": b, "r": r, "order": cert["order"],
            "P": cert["P"], "|A|": len(cert["A"]),
            "S_plus": S_plus,
            "A": cert["A"],
        })

    out["Z_pool_Lambda3"] = sum(out["z_Lambda3"]) / math.sqrt(6.0)
    out["Z_pool_Phi"] = sum(out["z_Phi"]) / math.sqrt(6.0)
    max_z_lam = max(abs(x) for x in out["z_Lambda3"])
    max_z_phi = max(abs(x) for x in out["z_Phi"])
    out["max_abs_z_Lambda3"] = max_z_lam
    out["max_abs_z_Phi"] = max_z_phi
    identities_ok = (out["parseval_violations"] == 0 and out["fourier_violations"] == 0
                     and out["roth_violations"] == 0)
    stats_ok = (max_z_lam <= 3.0 and max_z_phi <= 3.0
                and abs(out["Z_pool_Lambda3"]) <= 2.5 and abs(out["Z_pool_Phi"]) <= 2.5)
    out["identities_ok"] = bool(identities_ok)
    out["stats_ok"] = bool(stats_ok)
    out["ok"] = bool(identities_ok and stats_ok and out["n_subsets"] == 246)
    # compact final JSON line
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
