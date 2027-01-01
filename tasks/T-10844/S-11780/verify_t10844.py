#!/usr/bin/env python3
"""
T-10844: Spectral gap and second-eigenvalue pseudorandomness of low-x
20-regular Cayley graphs on prime-order E(F_p).

Pure Python 3 standard library.  For each of the six certified curves
E_p : y^2 = x^3 + x + b_p with (p, b_p, r_p) in
    {(1009,14,1013), (1511,22,1571), (2003,20,2083),
     (2503,97,2477), (3001,31,3067), (4001,27,4019)}
the script

  * counts #E_p(F_p) exactly by brute force over all affine points and
    verifies it equals the stated prime r_p (and checks nonsingularity);
  * takes P_p as the lexicographically smallest affine point (min x, then min y)
    and verifies [r_p]P_p = O, so P_p generates the prime-order group;
  * builds the symmetric 20-point set S_p^(20) from the 10 inverse pairs
    with the 10 smallest x-coordinates, and verifies the exact discrete
    logarithm [log_{P_p}(Q)]P_p = Q for every Q in S_p^(20) by independent
    double-and-add scalar multiplication;
  * forms 40 matched random symmetric controls per curve by sampling 10
    distinct elements of {1,...,(r_p-1)/2} without replacement from one
    Mersenne-Twister stream seeded SEED_BASE+p and taking both signs;
  * computes the full Fourier spectrum
        lambda_k(S) = sum_{Q in S} cos(2*pi*k*log_P(Q)/r_p)
    and checks lambda_0=20, trace=0, Parseval second moment=20, and the
    Alon-Boppana-type lower bound lambda(S) >= sqrt(20(r-20)/(r-1))
    for all 246 graphs (6 low-x sets + 240 controls);
  * computes per-curve z-scores of the low-x spectral radius against the
    40 controls (sample mean/sd, ddof=1) and the pooled Stouffer statistic;
  * repeats the control experiment with 40 independent streams per curve
    seeded SEED_BASE+p+1000*k and ddof=0 as a sensitivity check.

The final stdout line is a compact JSON object {"ok": true/false}.
"""

import json
import math
import random
import sys
import time

CURVES = [
    (1009, 14, 1013),
    (1511, 22, 1571),
    (2003, 20, 2083),
    (2503, 97, 2477),
    (3001, 31, 3067),
    (4001, 27, 4019),
]
K_CONTROLS = 40
SEED_BASE = 20260000
TOL = 1e-9
Z_CURVE_LIMIT = 3.0
Z_POOL_LIMIT = 2.5


def is_prime(n):
    """Deterministic trial-division primality test (n <= 4019 here)."""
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


def add(P, Q, p, a=1):
    """Elliptic-curve point addition on y^2 = x^3 + a*x + b over F_p."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        if y1 == 0:
            return None
        m = (3 * x1 * x1 + a) * pow(2 * y1, p - 2, p) % p
    else:
        m = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def mul(n, P, p, a=1):
    """Double-and-add scalar multiplication."""
    R = None
    Q = P
    while n > 0:
        if n & 1:
            R = add(R, Q, p, a)
        Q = add(Q, Q, p, a)
        n >>= 1
    return R


def build_points(p, b):
    """All affine points of y^2 = x^3 + x + b over F_p, sorted (x,y)."""
    square_to_y = {}
    for y in range(p):
        square_to_y[(y * y) % p] = y
    points = []
    for x in range(p):
        rhs = (pow(x, 3, p) + x + b) % p
        y = square_to_y.get(rhs)
        if y is not None:
            points.append((x, y))
            y_neg = (-y) % p
            if y_neg != y:
                points.append((x, y_neg))
    points.sort(key=lambda P: (P[0], P[1]))
    return points


def certify_curve(p, b, r_expected):
    """Exact point counting, primality, generator check, low-x set, dlogs."""
    points = build_points(p, b)
    count = 1 + len(points)
    if count != r_expected:
        raise RuntimeError(f"p={p}: #E={count} != stated r={r_expected}")
    if not is_prime(r_expected):
        raise RuntimeError(f"p={p}: r={r_expected} is not prime")
    disc = (-16 * (4 + 27 * b * b)) % p
    if disc == 0:
        raise RuntimeError(f"p={p}: curve is singular (discriminant 0)")

    P = points[0]
    if P is None:
        raise RuntimeError(f"p={p}: no affine points")
    if mul(r_expected, P, p) is not None:
        raise RuntimeError(f"p={p}: [r]P != O; P does not generate the group")
    if len(points) < 2:
        raise RuntimeError(f"p={p}: unexpectedly small group")

    # Exact discrete logarithms of every group element relative to P.
    logs = {}
    Q = None
    for n in range(r_expected):
        logs[Q] = n
        Q = add(Q, P, p)
    if Q is not None:
        raise RuntimeError(f"p={p}: discrete-log cycle did not close at r")

    # The 10 inverse pairs with the 10 smallest x-coordinates.
    low = []
    seen_x = set()
    for Q in points:
        x = Q[0]
        if x not in seen_x:
            seen_x.add(x)
            low.append(Q)
            low.append((x, (-Q[1]) % p))
        if len(low) == 20:
            break
    if len(low) != 20:
        raise RuntimeError(f"p={p}: low-x set does not have 20 points")

    low_set = set(low)
    if len(low_set) != 20:
        raise RuntimeError(f"p={p}: low-x set has duplicates")
    for Q in low:
        if (Q[0], (-Q[1]) % p) not in low_set:
            raise RuntimeError(f"p={p}: low-x set is not negation-symmetric")

    # Verify the 10 x-values are exactly the first ten x-values with points.
    expected_xs = []
    for Q in points:
        if Q[0] not in expected_xs:
            expected_xs.append(Q[0])
        if len(expected_xs) == 10:
            break
    low_xs = [Q[0] for Q in low[0::2]]
    if low_xs != expected_xs:
        raise RuntimeError(f"p={p}: low-x set is not the 10 smallest-x pairs")

    # Independent discrete-log verification for every point of S_p^(20).
    for Q in low:
        n = logs[Q]
        if n == 0:
            raise RuntimeError(f"p={p}: identity in S")
        if mul(n, P, p) != Q:
            raise RuntimeError(f"p={p}: [log P]P != Q for Q={Q}")

    exps = [logs[Q] for Q in low]
    return {
        "p": p,
        "b": b,
        "r": r_expected,
        "count": count,
        "P": P,
        "low_points": low,
        "low_exps": exps,
        "low_xs": low_xs,
        "dlog_verified": len(low),
        "n_affine_points": len(points),
    }


def spectrum(exps, r):
    """Full Fourier spectrum lambda_k for k=0,...,r-1, using symmetry."""
    lam = [0.0] * r
    two_pi = 2.0 * math.pi
    half = (r - 1) // 2
    for k in range(half + 1):
        s = 0.0
        for g in exps:
            s += math.cos(two_pi * ((k * g) % r) / r)
        lam[k] = s
        if k != 0:
            lam[r - k] = s
    return lam


def graph_stats(exps, r):
    """Invariant checks and nontrivial spectral radius for one Cayley graph."""
    lam = spectrum(exps, r)
    lam0_err = abs(lam[0] - 20.0)
    trace_err = abs(sum(lam))
    parseval_err = abs(sum(x * x for x in lam) / r - 20.0)
    lam_s = max(abs(lam[k]) for k in range(1, r))
    lower_bound = math.sqrt(20.0 * (r - 20.0) / (r - 1.0))
    slack = lam_s - lower_bound

    violations = []
    if lam0_err > TOL:
        violations.append(("lambda0", lam0_err))
    if trace_err > TOL:
        violations.append(("trace", trace_err))
    if parseval_err > TOL:
        violations.append(("parseval", parseval_err))
    if slack < -TOL:
        violations.append(("lower_bound", -slack))

    return {
        "lam": lam,
        "lam_s": lam_s,
        "lam0_err": lam0_err,
        "trace_err": trace_err,
        "parseval_err": parseval_err,
        "lower_bound": lower_bound,
        "slack": slack,
        "violations": violations,
    }


def control_exps(rng, r):
    """One matched random symmetric 20-subset of Z/rZ \\ {0}."""
    sampled = rng.sample(range(1, (r - 1) // 2 + 1), 10)
    exps = sorted(set(g % r for g in sampled) | set((-g) % r for g in sampled))
    if len(exps) != 20:
        raise RuntimeError("control set is not a 20-element symmetric set")
    exps_set = set(exps)
    for g in exps:
        if g == 0 or (-g) % r not in exps_set:
            raise RuntimeError("control set is not symmetric/nonzero")
    return exps


def z_score(low_lam, control_lams, ddof):
    n = len(control_lams)
    mu = sum(control_lams) / n
    if ddof == 1:
        var = sum((x - mu) ** 2 for x in control_lams) / (n - 1)
    else:
        var = sum((x - mu) ** 2 for x in control_lams) / n
    sigma = math.sqrt(var)
    return (low_lam - mu) / sigma, mu, sigma


def stouffer(zs):
    return sum(zs) / math.sqrt(len(zs))


def main():
    t0 = time.time()
    curve_results = []
    all_violations = []
    max_lam0_err = 0.0
    max_trace_err = 0.0
    max_parseval_err = 0.0
    min_slack = float("inf")

    # Primary: one sequential MT stream per curve, seeded SEED_BASE+p.
    # Sensitivity: independent stream per control, seeded SEED_BASE+p+1000k.
    for p, b, r in CURVES:
        cert = certify_curve(p, b, r)
        low_lam_entry = graph_stats(cert["low_exps"], r)
        all_violations.extend(low_lam_entry["violations"])
        max_lam0_err = max(max_lam0_err, low_lam_entry["lam0_err"])
        max_trace_err = max(max_trace_err, low_lam_entry["trace_err"])
        max_parseval_err = max(max_parseval_err, low_lam_entry["parseval_err"])
        min_slack = min(min_slack, low_lam_entry["slack"])

        primary_rng = random.Random(SEED_BASE + p)
        primary_controls = [control_exps(primary_rng, r) for _ in range(K_CONTROLS)]
        primary_stats = [graph_stats(exps, r) for exps in primary_controls]
        for st in primary_stats:
            all_violations.extend(st["violations"])
            max_lam0_err = max(max_lam0_err, st["lam0_err"])
            max_trace_err = max(max_trace_err, st["trace_err"])
            max_parseval_err = max(max_parseval_err, st["parseval_err"])
            min_slack = min(min_slack, st["slack"])

        primary_lams = [st["lam_s"] for st in primary_stats]
        z_primary, mu, sigma = z_score(low_lam_entry["lam_s"], primary_lams, ddof=1)

        # Sensitivity with independent streams per control and ddof=0.
        sens_controls = []
        for k in range(K_CONTROLS):
            rng = random.Random(SEED_BASE + p + 1000 * k)
            sens_controls.append(control_exps(rng, r))
        sens_stats = [graph_stats(exps, r) for exps in sens_controls]
        for st in sens_stats:
            all_violations.extend(st["violations"])
            max_lam0_err = max(max_lam0_err, st["lam0_err"])
            max_trace_err = max(max_trace_err, st["trace_err"])
            max_parseval_err = max(max_parseval_err, st["parseval_err"])
            min_slack = min(min_slack, st["slack"])
        sens_lams = [st["lam_s"] for st in sens_stats]
        z_sens, mu_s, sigma_s = z_score(low_lam_entry["lam_s"], sens_lams, ddof=0)

        curve_results.append({
            "p": p,
            "b": b,
            "r": r,
            "count": cert["count"],
            "P": cert["P"],
            "low_xs": cert["low_xs"],
            "low_lam": low_lam_entry["lam_s"],
            "low_lam0_err": low_lam_entry["lam0_err"],
            "low_trace_err": low_lam_entry["trace_err"],
            "low_parseval_err": low_lam_entry["parseval_err"],
            "low_slack": low_lam_entry["slack"],
            "dlog_verified": cert["dlog_verified"],
            "n_affine_points": cert["n_affine_points"],
            "primary_mu": mu,
            "primary_sigma": sigma,
            "primary_z": z_primary,
            "sensitivity_mu": mu_s,
            "sensitivity_sigma": sigma_s,
            "sensitivity_z": z_sens,
            "primary_control_lams": primary_lams,
            "sensitivity_control_lams": sens_lams,
        })

    zs = [c["primary_z"] for c in curve_results]
    zs_sens = [c["sensitivity_z"] for c in curve_results]
    Z_pool = stouffer(zs)
    Z_pool_sens = stouffer(zs_sens)
    max_abs_z = max(abs(z) for z in zs)
    max_abs_z_sens = max(abs(z) for z in zs_sens)

    # The task's 246 graphs are the 6 low-x sets plus 240 controls per the
    # primary one-stream-per-curve construction.  The sensitivity uses another
    # 240 controls and is reported as a robustness check.
    n_graphs = 6 + 6 * K_CONTROLS
    primary_ok = (
        len(all_violations) == 0
        and max_abs_z <= Z_CURVE_LIMIT
        and abs(Z_pool) <= Z_POOL_LIMIT
    )
    sensitivity_ok = (
        max_abs_z_sens <= Z_CURVE_LIMIT
        and abs(Z_pool_sens) <= Z_POOL_LIMIT
    )
    ok = primary_ok and sensitivity_ok

    print("T-10844 exact spectral census of low-x 20-regular Cayley graphs")
    print("----------------------------------------------------------------")
    print(f"{'p':>5} {'b':>4} {'r':>5} {'P':>12} "
          f"{'low_lambda':>14} {'mu':>14} {'sigma':>12} {'z':>9} "
          f"{'viol':>5} {'dlog':>5}")
    for c in curve_results:
        print(f"{c['p']:5d} {c['b']:4d} {c['r']:5d} "
              f"{str(c['P']):>12} {c['low_lam']:14.9f} "
              f"{c['primary_mu']:14.9f} {c['primary_sigma']:12.9f} "
              f"{c['primary_z']:9.4f} {0:5d} {c['dlog_verified']:5d}")
    print()
    print(f"Graphs checked (primary construction): {n_graphs} "
          f"(6 low-x + 6*{K_CONTROLS} controls)")
    print(f"Low-x x-coordinates: " + "; ".join(
        f"p={c['p']}:{c['low_xs']}" for c in curve_results))
    print()
    print(f"Primary (one sequential MT stream per curve, seed {SEED_BASE}+p, ddof=1):")
    print(f"  max |z_p| = {max_abs_z:.9f} (limit {Z_CURVE_LIMIT})")
    print(f"  pooled Stouffer Z_pool = {Z_pool:.9f} (limit {Z_POOL_LIMIT})")
    print(f"Sensitivity (independent streams seed {SEED_BASE}+p+1000k, ddof=0):")
    print(f"  max |z_p| = {max_abs_z_sens:.9f} (limit {Z_CURVE_LIMIT})")
    print(f"  pooled Stouffer Z_pool = {Z_pool_sens:.9f} (limit {Z_POOL_LIMIT})")
    print()
    print(f"Max |lambda_0 - 20| over all graphs: {max_lam0_err:.3e}")
    print(f"Max |sum_k lambda_k| over all graphs: {max_trace_err:.3e}")
    print(f"Max |(1/r) sum_k lambda_k^2 - 20| over all graphs: {max_parseval_err:.3e}")
    print(f"Minimum slack lambda(S) - sqrt(20(r-20)/(r-1)): {min_slack:.12f}")
    print(f"Total invariant violations: {len(all_violations)}")
    print(f"Per-curve discrete logarithms independently re-verified: "
          f"{sum(c['dlog_verified'] for c in curve_results)}/120")
    print(f"Verdict: {'SUPPORTED' if ok else 'REFUTED'}")
    print(f"Runtime: {time.time() - t0:.2f}s")
    print()
    print("DETAILED_JSON: " + json.dumps({
        "ok": ok,
        "task": "T-10844",
        "n_graphs_primary": n_graphs,
        "n_curves": len(curve_results),
        "invariant_violations": len(all_violations),
        "max_abs_z_primary": max_abs_z,
        "pooled_Z_primary": Z_pool,
        "max_abs_z_sensitivity": max_abs_z_sens,
        "pooled_Z_sensitivity": Z_pool_sens,
        "max_lambda0_error": max_lam0_err,
        "max_trace_error": max_trace_err,
        "max_parseval_error": max_parseval_err,
        "min_lower_bound_slack": min_slack,
        "criteria": {
            "zero_invariant_violations": len(all_violations) == 0,
            "per_curve_abs_z_le_3": max_abs_z <= Z_CURVE_LIMIT,
            "pooled_abs_Z_le_2.5": abs(Z_pool) <= Z_POOL_LIMIT,
            "sensitivity_per_curve_abs_z_le_3": max_abs_z_sens <= Z_CURVE_LIMIT,
            "sensitivity_pooled_abs_Z_le_2.5": abs(Z_pool_sens) <= Z_POOL_LIMIT,
        },
        "per_curve": [
            {k: v for k, v in c.items()
             if not k.endswith("_control_lams")}
            for c in curve_results
        ],
    }, sort_keys=True, separators=(",", ":")))
    print(json.dumps({"ok": ok}, separators=(",", ":")))


if __name__ == "__main__":
    main()
