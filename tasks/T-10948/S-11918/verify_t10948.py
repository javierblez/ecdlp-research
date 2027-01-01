#!/usr/bin/env python3
"""
Independent verifier for T-10948.

Question: Does the negative additive-energy bias of the QR x-coordinate
subset A_QR persist on the six larger prime-order curves listed in T-10948,
while the 3-term arithmetic-progression count T3 stays random-like?

Construction follows T-10915 exactly:
  E_p: y^2 = x^3 + x + b over F_p
  A_QR = {Q = (x,y) in E(F_p) \\ {O} : x^((p-1)/2) == 1 (mod p)}
Controls are K=40 uniformly random negation-symmetric subsets of the same
even size m, obtained by sampling m/2 unordered negation pairs {k, r-k}
from 1 <= k <= (r-1)/2 without replacement.

Counts are exact:
  g(s) = # ordered pairs (a,b) in A^2 with a+b == s (mod r)
  E2(A) = sum_s g(s)^2
  T3(A) = sum_{b in A} g(2b mod r)   [equals # (Q1,Q2,Q3): Q1+Q3 = 2Q2]
Fourier checks use f_hat(k) = sum_{x in A} exp(-2*pi*i*k*x/r):
  T3 = (1/r) sum_k conj(f_hat(k))^2 * f_hat(2k)
  E2 = (1/r) sum_k |f_hat(k)|^4
"""

import json
import math
import random
import sys

CURVES = [
    (1103, 26, 1091),
    (1201, 26, 1153),
    (1301, 4, 1327),
    (1451, 5, 1447),
    (1511, 22, 1571),
    (1601, 48, 1553),
]
A_COEFF = 1
K_CONTROLS = 40
SEED_BASE = 10948


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def sqrt_mod_p(n, p):
    """Tonelli-Shanks square root modulo odd prime p; returns None if non-residue."""
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while i < m and t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def point_add(P, Q, a, p):
    """Affine elliptic-curve addition; None denotes the point at infinity."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def point_mul(k, P, a, p):
    if k == 0 or P is None:
        return None
    if k < 0:
        P = (P[0], (-P[1]) % p)
        k = -k
    R = None
    Q = P
    while k:
        if k & 1:
            R = point_add(R, Q, a, p)
        Q = point_add(Q, Q, a, p)
        k >>= 1
    return R


def direct_point_count(p, a, b):
    """Exact #E(F_p) = 1 + sum_x (1 + Legendre(x^3+ax+b, p))."""
    cnt = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            cnt += 2
    return cnt


def find_smallest_generator(p, a, b):
    """Return the lexicographically smallest affine point on the curve."""
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        y = sqrt_mod_p(rhs, p)
        if y is not None:
            y = min(y, (-y) % p)
            return (x, y)
    raise RuntimeError("no affine point found")


def pair_sum_counts(A, r):
    """Exact ordered pair-sum convolution g(s), E2 and T3 on Z/rZ."""
    m = len(A)
    g = [0] * r
    for i in range(m):
        ai = A[i]
        s = ai + ai
        if s >= r:
            s -= r
        g[s] += 1
        for j in range(i + 1, m):
            s = ai + A[j]
            if s >= r:
                s -= r
            g[s] += 2
    if sum(g) != m * m:
        raise RuntimeError("pair-sum mass mismatch")
    E2 = sum(v * v for v in g)
    T3 = 0
    for a in A:
        t = a + a
        if t >= r:
            t -= r
        T3 += g[t]
    return T3, E2, g


def dft_tables(r):
    twopi = 2.0 * math.pi
    cos_tab = [math.cos(twopi * j / r) for j in range(r)]
    sin_tab = [math.sin(twopi * j / r) for j in range(r)]
    return cos_tab, sin_tab


def direct_dft_from_indices(A, r, cos_tab, sin_tab):
    """f_hat(k) = sum_{x in A} exp(-2*pi*i*k*x/r)."""
    fhat = [0j] * r
    max_imag = 0.0
    for k in range(r):
        c = 0.0
        s = 0.0
        for x in A:
            idx = (k * x) % r
            c += cos_tab[idx]
            s -= sin_tab[idx]
        fhat[k] = complex(c, s)
        if abs(s) > max_imag:
            max_imag = abs(s)
    return fhat, max_imag


def random_negation_symmetric(r, m, rng):
    """Sample m/2 unordered negation pairs from 1..(r-1)/2 without replacement."""
    if m % 2 != 0:
        raise ValueError("m must be even for pair-sampled negation-symmetric subset")
    half = m // 2
    pair_ids = list(range(1, (r - 1) // 2 + 1))
    chosen = rng.sample(pair_ids, half)
    A = sorted(chosen + [r - x for x in chosen])
    if len(A) != m:
        raise RuntimeError("control size mismatch")
    return A


def analyze_curve(idx, p, b, r):
    a = A_COEFF
    curve_checks = {
        "p": p,
        "a": a,
        "b": b,
        "r_expected": r,
        "nonsingular": False,
        "point_count": None,
        "order_matches": False,
        "r_prime": False,
        "non_anomalous": False,
        "generator_order_ok": False,
    }

    disc = (4 * a * a * a + 27 * b * b) % p
    if disc == 0:
        raise RuntimeError(f"curve {p},{b} singular")
    curve_checks["nonsingular"] = True

    count = direct_point_count(p, a, b)
    curve_checks["point_count"] = count
    if count != r:
        raise RuntimeError(f"point count {count} != {r} for p={p}")
    curve_checks["order_matches"] = True
    if not is_prime(r):
        raise RuntimeError(f"r={r} not prime")
    curve_checks["r_prime"] = True
    if r == p:
        raise RuntimeError("anomalous curve")
    curve_checks["non_anomalous"] = True

    G = find_smallest_generator(p, a, b)
    if point_mul(r, G, a, p) is not None or G is None:
        raise RuntimeError("generator order check failed")
    curve_checks["generator_order_ok"] = True
    curve_checks["generator"] = [G[0], G[1]]

    # Enumerate [k]G for k=0..r-1 and record x-coordinates (index 0 is O).
    x_by_k = [None] * r
    current = None
    seen = set()
    for k in range(1, r):
        current = point_add(current, G, a, p)
        if current is None or current in seen:
            raise RuntimeError("group enumeration failed")
        seen.add(current)
        x_by_k[k] = current[0]

    # A_QR: exclude O (k=0) and x=0; include points with QR nonzero x.
    A = []
    for k in range(1, r):
        x = x_by_k[k]
        if x != 0 and pow(x, (p - 1) // 2, p) == 1:
            A.append(k)
    m = len(A)
    if m % 2 != 0 or m == 0:
        raise RuntimeError("A_QR size must be positive even")
    A_set = set(A)
    neg_violations = sum(1 for k in A if (r - k) % r not in A_set)
    if neg_violations != 0:
        raise RuntimeError("negation symmetry violation")

    T3_qr, E2_qr, g_qr = pair_sum_counts(A, r)

    # Exact Fourier checks.
    cos_tab, sin_tab = dft_tables(r)
    fhat, max_imag = direct_dft_from_indices(A, r, cos_tab, sin_tab)
    if max_imag >= 1e-9:
        raise RuntimeError(f"real-DFT imaginary residual too large: {max_imag}")

    t3_fourier = 0.0
    e2_fourier = 0.0
    for k in range(r):
        z = fhat[k]
        z2 = fhat[(2 * k) % r]
        # f_hat(-k) = conjugate(f_hat(k)); use exact real part of product.
        t3_fourier += ((z.conjugate() ** 2) * z2).real
        e2_fourier += abs(z) ** 4
    t3_fourier /= r
    e2_fourier /= r
    t3_diff = abs(T3_qr - t3_fourier)
    e2_diff = abs(E2_qr - e2_fourier)
    if t3_diff >= 1e-6:
        raise RuntimeError(f"Fourier 3-AP identity mismatch: {t3_diff}")
    if e2_diff >= 1e-6:
        raise RuntimeError(f"Fourier energy identity mismatch: {e2_diff}")

    # K deterministic controls, each sampled independently without replacement.
    T3_controls = []
    E2_controls = []
    for c in range(K_CONTROLS):
        seed = SEED_BASE + 1000 * idx + c
        rng = random.Random(seed)
        Ac = random_negation_symmetric(r, m, rng)
        Ac_set = set(Ac)
        if len(Ac) != m or any((r - x) % r not in Ac_set for x in Ac):
            raise RuntimeError("invalid control subset")
        t3c, e2c, _ = pair_sum_counts(Ac, r)
        T3_controls.append(t3c)
        E2_controls.append(e2c)

    mu_t3 = sum(T3_controls) / K_CONTROLS
    mu_e2 = sum(E2_controls) / K_CONTROLS
    sigma_t3 = math.sqrt(sum((v - mu_t3) ** 2 for v in T3_controls) / K_CONTROLS)
    sigma_e2 = math.sqrt(sum((v - mu_e2) ** 2 for v in E2_controls) / K_CONTROLS)
    if sigma_t3 == 0 or sigma_e2 == 0:
        raise RuntimeError("degenerate control variance")
    z_t3 = (T3_qr - mu_t3) / sigma_t3
    z_e2 = (E2_qr - mu_e2) / sigma_e2
    rel_deficit_e2_pct = (E2_qr - mu_e2) / mu_e2 * 100.0

    return {
        "idx": idx,
        "curve": curve_checks,
        "m": m,
        "virg": {"negation_symmetry_violations": neg_violations,
                 "max_imag_dft": max_imag,
                 "t3_fourier_diff": t3_diff,
                 "e2_fourier_diff": e2_diff},
        "T3_QR": T3_qr,
        "E2_QR": E2_qr,
        "mu_T3": mu_t3,
        "sigma_T3": sigma_t3,
        "z_T3": z_t3,
        "mu_E2": mu_e2,
        "sigma_E2": sigma_e2,
        "z_E2": z_e2,
        "rel_deficit_E2_pct": rel_deficit_e2_pct,
        "controls": {
            "K": K_CONTROLS,
            "seed_base": SEED_BASE,
            "T3_values": T3_controls,
            "E2_values": E2_controls,
        },
    }


def main():
    print("T-10948 verification: QR x-coordinate additive energy on six larger curves")
    results = []
    for idx, (p, b, r) in enumerate(CURVES):
        res = analyze_curve(idx, p, b, r)
        results.append(res)
        print(
            f"p={p} r={r} m={res['m']} "
            f"T3={res['T3_QR']} (z={res['z_T3']:+.4f}) "
            f"E2={res['E2_QR']} muE2={res['mu_E2']:.2f} "
            f"zE2={res['z_E2']:+.4f} rel={res['rel_deficit_E2_pct']:+.3f}%"
        )

    z_t3_list = [res["z_T3"] for res in results]
    z_e2_list = [res["z_E2"] for res in results]
    Z_pool_t3 = sum(z_t3_list) / math.sqrt(len(results))
    Z_pool_e2 = sum(z_e2_list) / math.sqrt(len(results))
    max_abs_z_t3 = max(abs(z) for z in z_t3_list)
    max_abs_z_e2 = max(abs(z) for z in z_e2_list)

    checks = {
        "max_abs_z_E2_gt_3": max_abs_z_e2 > 3.0,
        "Z_pool_E2_lt_minus_2_5": Z_pool_e2 < -2.5,
        "max_abs_z_T3_le_3": max_abs_z_t3 <= 3.0,
        "abs_Z_pool_T3_le_2_5": abs(Z_pool_t3) <= 2.5,
    }
    checks["hypothesis_supported"] = all(checks.values())

    out = {
        "ok": True,
        "task": "T-10948",
        "curves_certified": len(results),
        "K_controls": K_CONTROLS,
        "seed_base": SEED_BASE,
        "std_ddof": 0,
        "max_abs_z_T3": max_abs_z_t3,
        "max_abs_z_E2": max_abs_z_e2,
        "Z_pool_T3": Z_pool_t3,
        "Z_pool_E2": Z_pool_e2,
        "checks": checks,
        "hypothesis_supported": checks["hypothesis_supported"],
        "results": results,
    }
    with open("results_t10948.json", "w") as fh:
        json.dump(out, fh, indent=2, sort_keys=True)

    print(
        f"max|z(E2)|={max_abs_z_e2:.4f} Z_pool(E2)={Z_pool_e2:.4f} "
        f"max|z(T3)|={max_abs_z_t3:.4f} Z_pool(T3)={Z_pool_t3:.4f}"
    )
    print("SUPPORTED" if checks["hypothesis_supported"] else "REFUTED")
    print("ECDLP_RESULT_JSON: " + json.dumps({
        "ok": True,
        "task": "T-10948",
        "max_abs_z_E2": round(max_abs_z_e2, 6),
        "Z_pool_E2": round(Z_pool_e2, 6),
        "max_abs_z_T3": round(max_abs_z_t3, 6),
        "Z_pool_T3": round(Z_pool_t3, 6),
        "hypothesis_supported": checks["hypothesis_supported"],
    }, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
