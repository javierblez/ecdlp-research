#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9398 (D-06):
Measures the shortest-vector norm distribution lambda_1(L_k)/sqrt(r) of 2D ECDLP
relation lattices L_k = {(a, b) in Z^2 : a + b*k = 0 (mod r)} via exact-integer
Lagrange-Gauss reduction across 5 certified 39..41-bit prime-order elliptic curves
(2 j=0 CM curves + 3 generic curves, 2000 scalars each = 10,000 lattices).

Verifies exact lattice membership, determinant +-r, Lagrange optimality, exact
integer Hermite inequality 3*(||v1||^2)^2 <= 4*r^2 on 100% of samples, compares
against the exact Siegel-domain Haar expectation mu_Haar = 0.682679..., and tests
j=0 CM vs generic prime orders via both Welch's t-test and two-sample KS test.
"""

import json
import math
import random
import sys
import time


SEED = 9398
SAMPLES_PER_CURVE = 2000

# 5 certified prime-order curves with r in [2^38, 2^42]:
# (label, is_j0, p, a, b, r, Gx, Gy)
CURVES = [
    ("j0_cm_1", True, 1086719356081, 0, 22, 1086718295161, 1, 548238510766),
    ("j0_cm_2", True, 1086788155801, 0, 11, 1086787131883, 1, 890875904625),
    ("generic_1", False, 549755813911, 1, 91, 549756147371, 1, 63335992616),
    ("generic_2", False, 1099511627791, 1, 14, 1099510687747, 1, 4),
    ("generic_3", False, 2199023255579, 1, 139, 2199025215623, 1, 384558929982),
]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in [2, 325, 9375, 28178, 450775, 9780504, 1795265022]:
        if a % n == 0:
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


def mod_sqrt(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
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
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def j_invariant(a: int, b: int, p: int) -> int:
    num = (1728 * 4 * pow(a, 3, p)) % p
    den = (4 * pow(a, 3, p) + 27 * b * b) % p
    return (num * pow(den, -1, p)) % p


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
    # Unreduced double-and-add (never k %= r)
    if k == 0 or P is None:
        return None
    if k < 0:
        P = (P[0], (-P[1]) % p)
        k = -k
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def on_curve(P, a: int, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def lagrange_gauss_2d(u, v):
    """Exact-integer 2D Lagrange-Gauss lattice basis reduction (zero floating point)."""
    ux, uy = u
    vx, vy = v
    while True:
        nu = ux * ux + uy * uy
        nv = vx * vx + vy * vy
        if nv < nu:
            ux, uy, vx, vy = vx, vy, ux, uy
            nu, nv = nv, nu
        dot = ux * vx + uy * vy
        # Exact nearest integer to dot / nu (half-up)
        q = (2 * dot + nu) // (2 * nu)
        if q == 0:
            break
        vx -= q * ux
        vy -= q * uy
    return (ux, uy), (vx, vy)


def exact_haar_stats():
    """Exact Siegel-domain Haar expectation E[lambda_1/sqrt(det)] and SD for 2D unimodular lattices:
    mu = (2/pi) * int_{-1/2}^{1/2} (1 - x^2)^(-3/4) dx,
    E[lambda_1^2/det] = (3/(2*pi)) * ln(3)."""
    N = 100000
    a, b = -0.5, 0.5
    h = (b - a) / N
    s = 0.0
    for i in range(N + 1):
        x = a + i * h
        w = 1 if (i == 0 or i == N) else (4 if i % 2 == 1 else 2)
        s += w * ((1.0 - x * x) ** (-0.75))
    mu = (2.0 / math.pi) * (h / 3.0) * s
    m2 = (3.0 / (2.0 * math.pi)) * math.log(3.0)
    sd = math.sqrt(m2 - mu * mu)
    return mu, sd


def summary_stats(vals):
    n = len(vals)
    svals = sorted(vals)
    mean = sum(vals) / n
    med = svals[n // 2] if n % 2 else 0.5 * (svals[n // 2 - 1] + svals[n // 2])
    var = sum((x - mean) ** 2 for x in vals) / (n - 1)
    return mean, med, math.sqrt(var), svals[-1]


def welch_t_test(xs, ys):
    nx, ny = len(xs), len(ys)
    mx = sum(xs) / nx
    my = sum(ys) / ny
    vx = sum((x - mx) ** 2 for x in xs) / (nx - 1)
    vy = sum((y - my) ** 2 for y in ys) / (ny - 1)
    se = math.sqrt(vx / nx + vy / ny)
    t_stat = (mx - my) / se
    # For df ~ 8500, normal approximation to Student-t is exact to > 5 digits
    p_val = math.erfc(abs(t_stat) / math.sqrt(2.0))
    return t_stat, p_val


def ks_two_sample(xs, ys):
    sx = sorted(xs)
    sy = sorted(ys)
    nx, ny = len(sx), len(sy)
    i = j = 0
    d_max = 0.0
    while i < nx and j < ny:
        if sx[i] <= sy[j]:
            v = sx[i]
            while i < nx and sx[i] == v:
                i += 1
        else:
            v = sy[j]
            while j < ny and sy[j] == v:
                j += 1
        diff = abs(i / nx - j / ny)
        if diff > d_max:
            d_max = diff
    en = math.sqrt(nx * ny / (nx + ny))
    lam = (en + 0.12 + 0.11 / en) * d_max
    # Asymptotic Kolmogorov distribution tail P(K >= lam) = 2 * sum_{k=1}^inf (-1)^{k-1} exp(-2 k^2 lam^2)
    p_val = 0.0
    for k in range(1, 100):
        term = math.exp(-2.0 * k * k * lam * lam)
        p_val += term if (k % 2 == 1) else -term
        if term < 1e-15:
            break
    p_val = max(0.0, min(1.0, 2.0 * p_val))
    return d_max, p_val


def main():
    t0 = time.perf_counter()
    violations = 0
    hermite_bound = (4.0 / 3.0) ** 0.25
    mu_haar, sd_haar = exact_haar_stats()

    rng = random.Random(SEED)
    all_norms = []
    j0_norms = []
    generic_norms = []
    per_curve_means = []
    per_curve_medians = []
    per_curve_sds = []
    per_curve_maxs = []
    ec_relation_checks = 0
    hermite_pass_count = 0
    basis_verified_count = 0

    for label, is_j0, p, a, b, r, gx, gy in CURVES:
        # Certify curve parameters and exact prime order r in [2^38, 2^42]
        if not (is_prime(p) and is_prime(r) and r != p):
            violations += 1
        if not ((1 << 38) <= r <= (1 << 42)):
            violations += 1
        if abs(p + 1 - r) > 2 * math.isqrt(p):
            violations += 1
        j_val = j_invariant(a, b, p)
        if is_j0:
            if not (a == 0 and p % 3 == 1 and j_val == 0):
                violations += 1
        else:
            if j_val in (0, 1728 % p):
                violations += 1

        G = (gx, gy)
        if not on_curve(G, a, b, p) or ec_mul(r, G, a, p) is not None:
            violations += 1
        # Independent second point certification
        G2 = None
        for x2 in range(gx + 1, gx + 200):
            y2 = mod_sqrt((x2 * x2 * x2 + a * x2 + b) % p, p)
            if y2 is not None and y2 != 0:
                G2 = (x2, y2)
                break
        if G2 is None or ec_mul(r, G2, a, p) is not None:
            violations += 1

        sqrt_r = math.sqrt(r)
        r_sq = r * r
        curve_norms = []

        for idx in range(SAMPLES_PER_CURVE):
            k = rng.randrange(1, r)
            v1, v2 = lagrange_gauss_2d((r, 0), (-k, 1))
            a1, b1 = v1
            a2, b2 = v2

            # (1) Exact lattice membership a + b*k == 0 (mod r)
            if (a1 + b1 * k) % r != 0 or (a2 + b2 * k) % r != 0:
                violations += 1
            # (2) Exact determinant |det(v1, v2)| == r
            if abs(a1 * b2 - b1 * a2) != r:
                violations += 1
            # (3) Exact Lagrange-Gauss optimality postconditions
            n1_sq = a1 * a1 + b1 * b1
            n2_sq = a2 * a2 + b2 * b2
            dot12 = a1 * a2 + b1 * b2
            if not (0 < n1_sq <= n2_sq and 2 * abs(dot12) <= n1_sq):
                violations += 1
            basis_verified_count += 1

            # (4) Exact integer Hermite bound: ||v1||_2 / sqrt(r) <= (4/3)^(1/4) <=> 3*(||v1||^2)^2 <= 4*r^2
            if 3 * n1_sq * n1_sq <= 4 * r_sq:
                hermite_pass_count += 1
            else:
                violations += 1

            # Spot-check actual EC group relation [a1]G + [b1]([k]G) == O on first 10 scalars/curve
            if idx < 10:
                Q = ec_mul(k, G, a, p)
                rel = ec_add(ec_mul(a1, G, a, p), ec_mul(b1, Q, a, p), a, p)
                if rel is not None:
                    violations += 1
                ec_relation_checks += 1

            norm_val = math.sqrt(n1_sq) / sqrt_r
            curve_norms.append(norm_val)

        cm, cmed, csd, cmax = summary_stats(curve_norms)
        per_curve_means.append(round(cm, 6))
        per_curve_medians.append(round(cmed, 6))
        per_curve_sds.append(round(csd, 6))
        per_curve_maxs.append(round(cmax, 6))
        all_norms.extend(curve_norms)
        if is_j0:
            j0_norms.extend(curve_norms)
        else:
            generic_norms.extend(curve_norms)

    agg_mean, agg_med, agg_sd, agg_max = summary_stats(all_norms)
    j0_mean, j0_med, j0_sd, j0_max = summary_stats(j0_norms)
    gen_mean, gen_med, gen_sd, gen_max = summary_stats(generic_norms)

    rel_err_haar = abs(agg_mean - mu_haar) / mu_haar
    welch_t, welch_p = welch_t_test(j0_norms, generic_norms)
    ks_d, ks_p = ks_two_sample(j0_norms, generic_norms)

    hypothesis_supported = (
        hermite_pass_count == len(all_norms)
        and rel_err_haar <= 0.02
        and welch_p > 0.05
        and ks_p > 0.05
        and violations == 0
    )

    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"verify_t9398_lattice2d.py completed in {elapsed:.3f}s\n")

    out = {
        "task": "T-9398",
        "verdict": "supports" if hypothesis_supported else "refutes",
        "curves_certified": len(CURVES),
        "j0_curves": 2,
        "generic_curves": 3,
        "curve_orders": [c[5] for c in CURVES],
        "samples_per_curve": SAMPLES_PER_CURVE,
        "total_lattices": len(all_norms),
        "basis_verified_count": basis_verified_count,
        "hermite_pass_count": hermite_pass_count,
        "hermite_bound": round(hermite_bound, 6),
        "ec_relation_checks": ec_relation_checks,
        "haar_exact_mean": round(mu_haar, 6),
        "haar_exact_sd": round(sd_haar, 6),
        "aggregate_mean": round(agg_mean, 6),
        "aggregate_median": round(agg_med, 6),
        "aggregate_sd": round(agg_sd, 6),
        "aggregate_max": round(agg_max, 6),
        "relative_error_vs_haar": round(rel_err_haar, 6),
        "j0_mean": round(j0_mean, 6),
        "j0_median": round(j0_med, 6),
        "j0_sd": round(j0_sd, 6),
        "j0_max": round(j0_max, 6),
        "generic_mean": round(gen_mean, 6),
        "generic_median": round(gen_med, 6),
        "generic_sd": round(gen_sd, 6),
        "generic_max": round(gen_max, 6),
        "per_curve_means": per_curve_means,
        "per_curve_medians": per_curve_medians,
        "per_curve_sds": per_curve_sds,
        "per_curve_maxs": per_curve_maxs,
        "welch_t_stat": round(welch_t, 6),
        "welch_p_value": round(welch_p, 6),
        "ks_d_stat": round(ks_d, 6),
        "ks_p_value": round(ks_p, 6),
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
    if violations != 0:
        sys.exit(1)


if __name__ == "__main__":
    main()
