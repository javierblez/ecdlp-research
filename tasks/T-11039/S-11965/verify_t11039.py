#!/usr/bin/env python3
"""
Verification script for T-11039: Spectral-radius bias of Legendre x-coordinate
subsets A_QR and A_NQR at M=500 matched random symmetric controls.

Computes, for each of six certified prime-order curves E1..E6:
  1. Curve certification (p, r prime, r != p, P on curve, [r]P = O, exact order r)
  2. A_QR = {k in (Z/rZ)^* : (x([k]P)/p) = 1} and
     A_NQR = {k in (Z/rZ)^* : (x([k]P)/p) = -1}
  3. Negation symmetry and Parseval relative error < 1e-6
  4. Exact additive energy E2(A) and spectral radius Lambda(A) = max_{t!=0}|hat(t)|
  5. M=500 deterministic SHA-256-seeded matched random negation-symmetric controls
     per curve/subset; control mean/sd with ddof=0; per-curve z-scores
  6. Z_pool = (1/sqrt(6)) * sum_j z_j
  7. Hypothesis: SUPPORTED iff Z_pool(E2)<-2.5, Z_pool(Lambda)<-2.5,
     max_j|z_Lambda|>3.0 for BOTH A_QR and A_NQR; else REFUTED.
"""

import hashlib
import json
import math
import random
import sys

try:
    import numpy as np
    HAS_NUMPY = True
except ImportError:
    HAS_NUMPY = False

# Curves: (name, p, a, b, r, Px, Py)
CURVES = [
    ("E1", 503, 1, 12, 523, 1, 84),
    ("E2", 607, 1, 7, 577, 1, 604),
    ("E3", 719, 1, 7, 739, 1, 3),
    ("E4", 827, 1, 15, 823, 2, 822),
    ("E5", 947, 1, 21, 967, 2, 160),
    ("E6", 1063, 1, 6, 1061, 1, 819),
]

M = 500  # number of matched random controls per curve/subset


def is_prime(n):
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def modinv(a, m):
    return pow(a % m, -1, m)


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if x1 == x2:
        m = (3 * x1 * x1 + a) * modinv(2 * y1, p) % p
    else:
        m = (y2 - y1) * modinv(x2 - x1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, a):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p, a)
        Q = ec_add(Q, Q, p, a)
        k >>= 1
    return R


def legendre_symbol(x, p):
    x %= p
    if x == 0:
        return 0
    return 1 if pow(x, (p - 1) // 2, p) == 1 else -1


def certify_curve(name, p, a, b, r, Px, Py):
    violations = []
    if not is_prime(p):
        violations.append(f"p={p} is not prime")
    if not is_prime(r):
        violations.append(f"r={r} is not prime")
    if r == p:
        violations.append(f"r == p == {p}")
    disc = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
    if disc == 0:
        violations.append("discriminant is 0 mod p")
    P = (Px, Py)
    lhs = (Py * Py) % p
    rhs = (Px * Px * Px + a * Px + b) % p
    if lhs != rhs:
        violations.append(f"P not on curve: {lhs} != {rhs}")
    # Incremental scalar multiplication to check [r]P = O and build all [k]P
    R = None
    pts = [None] * (r + 1)
    pts[0] = None
    Q = P
    for k in range(1, r + 1):
        R = ec_add(R, Q, p, a) if k > 1 else P
        pts[k] = R
    if pts[r] is not None:
        violations.append(f"[r]P != O: got {pts[r]}")
    if P is None:
        violations.append("P is the point at infinity")
    return violations, pts


def compute_subsets(name, p, a, b, r, Px, Py, pts):
    A_QR = []
    A_NQR = []
    excluded = 0
    for k in range(1, r):
        kP = pts[k]
        if kP is None:
            excluded += 1
            continue
        x = kP[0]
        ls = legendre_symbol(x, p)
        if ls == 1:
            A_QR.append(k)
        elif ls == -1:
            A_NQR.append(k)
        else:
            excluded += 1
    return A_QR, A_NQR, excluded


def check_negation_symmetry(A, r):
    S = set(A)
    for k in A:
        if (r - k) % r not in S:
            return False
    return True


def compute_E2(A, r):
    counts = [0] * r
    for a1 in A:
        for a2 in A:
            counts[(a1 + a2) % r] += 1
    return sum(c * c for c in counts)


def compute_Lambda(A, r):
    max_val = 0.0
    max_t = 0
    for t in range(1, r):
        s = 0.0
        for a in A:
            s += math.cos(2 * math.pi * a * t / r)
        if abs(s) > max_val:
            max_val = abs(s)
            max_t = t
    return max_val, max_t


def parseval_check(A, r):
    total = 0.0
    for t in range(r):
        s = 0.0
        for a in A:
            s += math.cos(2 * math.pi * a * t / r)
        total += s * s
    expected = r * len(A)
    return abs(total - expected) / expected


def compute_E2_numpy(A, r):
    A_arr = np.array(A, dtype=np.int64)
    sums = (A_arr[:, None] + A_arr[None, :]) % r
    counts = np.bincount(sums.ravel(), minlength=r)
    return int(np.sum(counts.astype(np.int64) ** 2))


def compute_Lambda_numpy(A, r):
    A_arr = np.array(A, dtype=np.float64)
    t_arr = np.arange(1, r, dtype=np.float64)[:, None]
    cos_matrix = np.cos(2 * math.pi * A_arr[None, :] * t_arr / r)
    hat = cos_matrix.sum(axis=1)
    abs_hat = np.abs(hat)
    max_idx = int(np.argmax(abs_hat))
    return float(abs_hat[max_idx]), max_idx + 1


def parseval_check_numpy(A, r):
    A_arr = np.array(A, dtype=np.float64)
    t_arr = np.arange(r, dtype=np.float64)[:, None]
    cos_matrix = np.cos(2 * math.pi * A_arr[None, :] * t_arr / r)
    hat = cos_matrix.sum(axis=1)
    total = float(np.sum(hat ** 2))
    expected = r * len(A)
    return abs(total - expected) / expected


def seed_for(curve, family, i):
    s = f"T-11035-FOLLOW|{curve}|{family}|{i}"
    return int.from_bytes(hashlib.sha256(s.encode()).digest()[:16], 'big')


def generate_control(seed, half_size, r):
    rng = random.Random(seed)
    indices = rng.sample(range(1, (r - 1) // 2 + 1), half_size)
    result = []
    for i in indices:
        result.append(i)
        result.append(r - i)
    return sorted(result)


def z_score(observed, control_values):
    M = len(control_values)
    mean = sum(control_values) / M
    var = sum((x - mean) ** 2 for x in control_values) / M  # ddof=0
    sd = math.sqrt(var)
    if sd == 0:
        return 0.0, mean, sd
    return (observed - mean) / sd, mean, sd


def main():
    results = {
        "task": "T-11039",
        "M": M,
        "curves": [],
    }

    all_certified = True
    all_negation = True
    all_parseval = True

    z_E2_QR, z_Lambda_QR = [], []
    z_E2_NQR, z_Lambda_NQR = [], []

    for name, p, a, b, r, Px, Py in CURVES:
        print(f"\n=== {name}: p={p}, a={a}, b={b}, r={r}, P=({Px},{Py}) ===", flush=True)

        violations, pts = certify_curve(name, p, a, b, r, Px, Py)
        certified = len(violations) == 0
        if certified:
            print(f"  CERTIFIED: p,r prime, r!=p, P on curve, [r]P=O, exact order r", flush=True)
        else:
            print(f"  CERTIFICATION FAILED: {violations}", flush=True)
            all_certified = False

        A_QR, A_NQR, excluded = compute_subsets(name, p, a, b, r, Px, Py, pts)
        print(f"  |A_QR|={len(A_QR)} |A_NQR|={len(A_NQR)} excluded(Legendre=0)={excluded}", flush=True)

        neg_QR = check_negation_symmetry(A_QR, r)
        neg_NQR = check_negation_symmetry(A_NQR, r)
        print(f"  Negation symmetry: QR={neg_QR} NQR={neg_NQR}", flush=True)
        if not (neg_QR and neg_NQR):
            all_negation = False

        if HAS_NUMPY:
            pv_QR = parseval_check_numpy(A_QR, r)
            pv_NQR = parseval_check_numpy(A_NQR, r)
        else:
            pv_QR = parseval_check(A_QR, r)
            pv_NQR = parseval_check(A_NQR, r)
        print(f"  Parseval rel err: QR={pv_QR:.3e} NQR={pv_NQR:.3e}", flush=True)
        if pv_QR >= 1e-6 or pv_NQR >= 1e-6:
            all_parseval = False

        if HAS_NUMPY:
            E2_QR = compute_E2_numpy(A_QR, r)
            Lambda_QR, t_QR = compute_Lambda_numpy(A_QR, r)
            E2_NQR = compute_E2_numpy(A_NQR, r)
            Lambda_NQR, t_NQR = compute_Lambda_numpy(A_NQR, r)
        else:
            E2_QR = compute_E2(A_QR, r)
            Lambda_QR, t_QR = compute_Lambda(A_QR, r)
            E2_NQR = compute_E2(A_NQR, r)
            Lambda_NQR, t_NQR = compute_Lambda(A_NQR, r)
        print(f"  E2: QR={E2_QR} NQR={E2_NQR}", flush=True)
        print(f"  Lambda: QR={Lambda_QR:.6f} (t={t_QR}) NQR={Lambda_NQR:.6f} (t={t_NQR})", flush=True)

        half_QR = len(A_QR) // 2
        half_NQR = len(A_NQR) // 2

        c_E2_QR, c_Lambda_QR = [], []
        c_E2_NQR, c_Lambda_NQR = [], []

        for i in range(M):
            seed = seed_for(name, "QR", i)
            ctrl = generate_control(seed, half_QR, r)
            c_E2_QR.append(compute_E2_numpy(ctrl, r) if HAS_NUMPY else compute_E2(ctrl, r))
            c_Lambda_QR.append(compute_Lambda_numpy(ctrl, r)[0] if HAS_NUMPY else compute_Lambda(ctrl, r)[0])

            seed = seed_for(name, "NQR", i)
            ctrl = generate_control(seed, half_NQR, r)
            c_E2_NQR.append(compute_E2_numpy(ctrl, r) if HAS_NUMPY else compute_E2(ctrl, r))
            c_Lambda_NQR.append(compute_Lambda_numpy(ctrl, r)[0] if HAS_NUMPY else compute_Lambda(ctrl, r)[0])

        z_E2_q, mean_E2_q, sd_E2_q = z_score(E2_QR, c_E2_QR)
        z_L_q, mean_L_q, sd_L_q = z_score(Lambda_QR, c_Lambda_QR)
        z_E2_n, mean_E2_n, sd_E2_n = z_score(E2_NQR, c_E2_NQR)
        z_L_n, mean_L_n, sd_L_n = z_score(Lambda_NQR, c_Lambda_NQR)

        print(f"  z-scores: E2_QR={z_E2_q:.4f} Lambda_QR={z_L_q:.4f}", flush=True)
        print(f"  z-scores: E2_NQR={z_E2_n:.4f} Lambda_NQR={z_L_n:.4f}", flush=True)

        z_E2_QR.append(z_E2_q)
        z_Lambda_QR.append(z_L_q)
        z_E2_NQR.append(z_E2_n)
        z_Lambda_NQR.append(z_L_n)

        results["curves"].append({
            "name": name, "p": p, "a": a, "b": b, "r": r,
            "Px": Px, "Py": Py,
            "certified": certified,
            "violations": violations,
            "size_QR": len(A_QR), "size_NQR": len(A_NQR), "excluded": excluded,
            "negation_QR": neg_QR, "negation_NQR": neg_NQR,
            "parseval_rel_err_QR": pv_QR, "parseval_rel_err_NQR": pv_NQR,
            "E2_QR": E2_QR, "E2_NQR": E2_NQR,
            "Lambda_QR": Lambda_QR, "Lambda_NQR": Lambda_NQR,
            "t_max_QR": t_QR, "t_max_NQR": t_NQR,
            "z_E2_QR": z_E2_q, "z_Lambda_QR": z_L_q,
            "z_E2_NQR": z_E2_n, "z_Lambda_NQR": z_L_n,
            "control_mean_E2_QR": mean_E2_q, "control_sd_E2_QR": sd_E2_q,
            "control_mean_Lambda_QR": mean_L_q, "control_sd_Lambda_QR": sd_L_q,
            "control_mean_E2_NQR": mean_E2_n, "control_sd_E2_NQR": sd_E2_n,
            "control_mean_Lambda_NQR": mean_L_n, "control_sd_Lambda_NQR": sd_L_n,
        })

    # Z_pool
    Z_pool_E2_QR = sum(z_E2_QR) / math.sqrt(6)
    Z_pool_Lambda_QR = sum(z_Lambda_QR) / math.sqrt(6)
    Z_pool_E2_NQR = sum(z_E2_NQR) / math.sqrt(6)
    Z_pool_Lambda_NQR = sum(z_Lambda_NQR) / math.sqrt(6)
    max_z_Lambda_QR = max(abs(z) for z in z_Lambda_QR)
    max_z_Lambda_NQR = max(abs(z) for z in z_Lambda_NQR)

    print(f"\n=== Z_POOL (6 curves, M={M} controls) ===", flush=True)
    print(f"  A_QR:  Z_pool(E2)={Z_pool_E2_QR:.4f} Z_pool(Lambda)={Z_pool_Lambda_QR:.4f} max|z_Lambda|={max_z_Lambda_QR:.4f}", flush=True)
    print(f"  A_NQR: Z_pool(E2)={Z_pool_E2_NQR:.4f} Z_pool(Lambda)={Z_pool_Lambda_NQR:.4f} max|z_Lambda|={max_z_Lambda_NQR:.4f}", flush=True)

    qr_ok = Z_pool_E2_QR < -2.5 and Z_pool_Lambda_QR < -2.5 and max_z_Lambda_QR > 3.0
    nqr_ok = Z_pool_E2_NQR < -2.5 and Z_pool_Lambda_NQR < -2.5 and max_z_Lambda_NQR > 3.0

    print(f"\n  A_QR threshold pass: {qr_ok}", flush=True)
    print(f"  A_NQR threshold pass: {nqr_ok}", flush=True)
    print(f"  All certified: {all_certified} All negation: {all_negation} All parseval: {all_parseval}", flush=True)

    supported = qr_ok and nqr_ok and all_certified and all_negation and all_parseval
    outcome = "supports" if supported else "refutes"

    print(f"\n=== HYPOTHESIS: {outcome.upper()} ===", flush=True)

    results.update({
        "Z_pool_E2_QR": Z_pool_E2_QR,
        "Z_pool_Lambda_QR": Z_pool_Lambda_QR,
        "max_z_Lambda_QR": max_z_Lambda_QR,
        "Z_pool_E2_NQR": Z_pool_E2_NQR,
        "Z_pool_Lambda_NQR": Z_pool_Lambda_NQR,
        "max_z_Lambda_NQR": max_z_Lambda_NQR,
        "supported": supported,
        "all_certified": all_certified,
        "all_negation": all_negation,
        "all_parseval": all_parseval,
        "qr_ok": qr_ok,
        "nqr_ok": nqr_ok,
        "outcome": outcome,
    })

    with open("results.json", "w") as f:
        json.dump(results, f, indent=2)
    print(json.dumps({"ok": True, "outcome": outcome, "supported": supported}), flush=True)


if __name__ == "__main__":
    main()
