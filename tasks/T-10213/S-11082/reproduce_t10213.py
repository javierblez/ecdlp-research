#!/usr/bin/env python3
"""
T-10213 reproduction script (pure Python + numpy).
Spectral expansion of small-x Cayley graphs on prime-order curves E(F_p): y^2 = x^3 + x + b.

Deterministic and seeded. Deterministically selects the first 8 primes p >= 1009 for which
the smallest b >= 1 gives a nonsingular curve of prime order r != p. For each curve and
each k in {8, 16, 32} builds S_x(k) from the k smallest-x negation pairs, computes the
exact normalized spectral radius lambda(S_x(k)), verifies the Parseval lower bound, and
compares against M = 50 seeded random symmetric controls of size 2k.

Runtime target: well under 90 s.
"""
import json
import math
import random
import sys

import numpy as np

A = 1                      # curve coefficient a in y^2 = x^3 + a*x + b
K_VALUES = (8, 16, 32)
M_CONTROLS = 50
P_MIN = 1009
NUM_CURVES = 8
MASTER_SEED = 10213
Z_THRESHOLD = 2.5
POOLED_Z_LIMIT = 0.5
MIN_CELLS_PASS = 22      # of 24


# --------------------------------------------------------------------------- # helpers


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    i = 5
    w = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += w
        w = 6 - w
    return True


def next_prime_at_least(n):
    if n <= 2:
        return 2
    n = n + 1 if n % 2 == 0 else n
    while not is_prime(n):
        n += 2
    return n


def legendre_buckets(p):
    """Map each quadratic residue to the list of its square roots mod p."""
    buckets = [[] for _ in range(p)]
    for y in range(p):
        buckets[(y * y) % p].append(y)
    return buckets


def affine_points(p, b, buckets):
    """All affine points (x, y) on y^2 = x^3 + x + b over F_p."""
    pts = []
    for x in range(p):
        rhs = (x * x * x + x + b) % p
        for y in buckets[rhs]:
            pts.append((x, y))
    return pts


def ec_add(P, Q, p):
    """Elliptic-curve point addition on y^2 = x^3 + x + b (a = 1). None is O."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = (3 * x1 * x1 + A) * pow(2 * y1, p - 2, p) % p
    else:
        m = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


# --------------------------------------------------------------------------- # curve selection


def find_curves():
    """First NUM_CURVES primes p >= 1009 admitting smallest b>=1 with prime order r != p."""
    curves = []
    p = P_MIN
    while len(curves) < NUM_CURVES:
        p = next_prime_at_least(p)
        buckets = legendre_buckets(p)
        found = None
        b = 1
        while b <= 8 * p:  # safety; a suitable b is expected almost immediately
            if (4 + 27 * b * b) % p == 0:
                b += 1
                continue
            pts = affine_points(p, b, buckets)
            r = len(pts) + 1
            if r != p and is_prime(r):
                found = {"p": p, "b": b, "r": r, "pts": pts}
                break
            b += 1
        if found is not None:
            curves.append(found)
        p = next_prime_at_least(p + 1)
    return curves


# --------------------------------------------------------------------------- # spectral quantities


def generator(pts):
    """Point of smallest x, then smallest y (r is prime => any non-O point generates)."""
    xmin = min(x for x, y in pts)
    ymin = min(y for x, y in pts if x == xmin)
    return (xmin, ymin)


def log_table(P, r, p):
    """Map every affine point to its discrete log base P (brute force, r is tiny)."""
    tab = {}
    R = P
    for n in range(1, r):
        tab[R] = n
        R = ec_add(R, P, p)
    return tab


def small_x_logs(pts, tab, k):
    """Logs a_j of the k negation pairs with the smallest affine x-coordinates."""
    by_x = {}
    for x, y in pts:
        by_x.setdefault(x, []).append(y)
    xs = sorted(by_x)[:k]
    logs = []
    for x in xs:
        y = min(by_x[x])          # representative of the ± pair; cos is sign-invariant
        logs.append(tab[(x, y)])
    return logs


def spectral_radius(logs, r, k):
    """lambda(S) = max_{1 <= m <= (r-1)/2} |(1/k) sum_j cos(2 pi m a_j / r)|."""
    m = np.arange(1, (r - 1) // 2 + 1, dtype=np.float64)
    a = np.asarray(logs, dtype=np.float64)
    ang = 2.0 * np.pi * np.outer(m, a) / r
    vals = np.cos(ang).sum(axis=1) / k
    return float(np.max(np.abs(vals)))


def random_logs(rng, r, k):
    """Logs of k random negation pairs in Z/rZ \\ {0} (symmetric set of size 2k)."""
    half = (r - 1) // 2
    return sorted(rng.sample(range(1, half + 1), k))


def pstdev(values):
    mu = sum(values) / len(values)
    return math.sqrt(sum((v - mu) ** 2 for v in values) / len(values))


# --------------------------------------------------------------------------- # main


def main():
    curves = find_curves()
    assert len(curves) == NUM_CURVES, curves

    cells = []
    all_z = []
    parseval_ok = 0
    z_pass = 0

    for ci, c in enumerate(curves):
        p, b, r, pts = c["p"], c["b"], c["r"], c["pts"]
        P = generator(pts)
        tab = log_table(P, r, p)
        assert len(tab) == r - 1

        for k in K_VALUES:
            logs_x = small_x_logs(pts, tab, k)
            lam_x = spectral_radius(logs_x, r, k)
            bound = math.sqrt((r - 2 * k) / (2 * k * (r - 1)))
            pv_ok = lam_x >= bound - 1e-12
            parseval_ok += 1 if pv_ok else 0

            rng = random.Random(MASTER_SEED * 7919 + ci * 100 + k)
            controls = [spectral_radius(random_logs(rng, r, k), r, k)
                        for _ in range(M_CONTROLS)]
            mu = sum(controls) / M_CONTROLS
            sigma = pstdev(controls)
            z = (lam_x - mu) / sigma if sigma > 0 else 0.0
            all_z.append(z)
            z_pass += 1 if abs(z) <= Z_THRESHOLD else 0

            cells.append({
                "cell": ci + 1, "p": p, "b": b, "r": r, "k": k,
                "lambda_small_x": lam_x,
                "parseval_bound": bound,
                "parseval_ok": bool(pv_ok),
                "mu_rand": mu, "sigma_rand": sigma,
                "z": z, "abs_z_le_25": bool(abs(z) <= Z_THRESHOLD),
            })

    pooled_mean_z = sum(all_z) / len(all_z)

    hypothesis = (
        parseval_ok == len(cells)
        and z_pass >= MIN_CELLS_PASS
        and -POOLED_Z_LIMIT <= pooled_mean_z <= POOLED_Z_LIMIT
    )
    outcome = "supports" if hypothesis else ("refutes" if z_pass < MIN_CELLS_PASS or parseval_ok < len(cells) else "inconclusive")

    # ---- stdout report -------------------------------------------------
    print("T-10213: spectral expansion of small-x Cayley graphs (E: y^2 = x^3 + x + b)")
    print("Curves: " + ", ".join(f"p={c['p']} b={c['b']} r={c['r']}" for c in curves))
    print(f"Cells: {len(cells)}  Parseval ok: {parseval_ok}/{len(cells)}  |z|<=2.5: {z_pass}/{len(cells)}  pooled mean z: {pooled_mean_z:+.4f}")
    print(f"{'#':>2} {'p':>6} {'b':>3} {'r':>6} {'k':>3} {'lambda':>10} {'bound':>10} {'PV':>3} {'mu':>9} {'sigma':>9} {'z':>8} {'|z|<=2.5':>9}")
    for c in cells:
        print(f"{c['cell']:>2} {c['p']:>6} {c['b']:>3} {c['r']:>6} {c['k']:>3} "
              f"{c['lambda_small_x']:>10.6f} {c['parseval_bound']:>10.6f} "
              f"{int(c['parseval_ok']):>3} {c['mu_rand']:>9.6f} {c['sigma_rand']:>9.6f} "
              f"{c['z']:>+8.4f} {str(c['abs_z_le_25']):>9}")
    print(f"\nHypothesis: {'SUPPORTS' if hypothesis else 'REFUTES/INCONCLUSIVE'}  -> outcome={outcome}")

    # ---- results.json + REPORT.md --------------------------------------
    results = {
        "ok": True,
        "outcome": outcome,
        "hypothesis_supported": bool(hypothesis),
        "curves": [(c["p"], c["b"], c["r"]) for c in curves],
        "cells": cells,
        "summary": {
            "num_cells": len(cells),
            "parseval_ok": parseval_ok,
            "z_pass": z_pass,
            "pooled_mean_z": pooled_mean_z,
        },
    }
    with open("results.json", "w") as f:
        json.dump(results, f, indent=2)

    lines = [
        "# T-10213 Result Report",
        "",
        "## Task",
        "Spectral expansion of small-x Cayley graphs on prime-order curves E(F_p): y^2 = x^3 + x + b.",
        "",
        "## Method",
        "- First 8 primes p >= 1009 with smallest b >= 1 giving nonsingular curve of prime order r != p.",
        "- Generator P = point of smallest x then smallest y (r prime => P generates).",
        "- S_x(k) = k smallest-x negation pairs; a_j = log_P(Q_j).",
        "- lambda(S) = max_{1<=m<=(r-1)/2} |(1/k) sum_j cos(2 pi m a_j / r)|.",
        "- Parseval bound: lambda(S) >= sqrt((r - 2k) / (2k(r - 1))).",
        f"- M = {M_CONTROLS} seeded random symmetric controls per cell; z = (lambda - mu_rand) / sigma_rand.",
        "",
        "## Curves (p, b, r)",
    ]
    for c in curves:
        lines.append(f"- p={c['p']}, b={c['b']}, r={c['r']}")
    lines += [
        "",
        "## Per-cell results",
        "| cell | p | b | r | k | lambda | parseval_bound | parseval_ok | mu_rand | sigma_rand | z | |z|<=2.5 |",
    ]
    for c in cells:
        lines.append(f"| {c['cell']} | {c['p']} | {c['b']} | {c['r']} | {c['k']} | "
                     f"{c['lambda_small_x']:.6f} | {c['parseval_bound']:.6f} | {c['parseval_ok']} | "
                     f"{c['mu_rand']:.6f} | {c['sigma_rand']:.6f} | {c['z']:+.4f} | {c['abs_z_le_25']} |")
    lines += [
        "",
        "## Aggregate",
        f"- Parseval bound satisfied: {parseval_ok}/{len(cells)}",
        f"- Cells with |z| <= {Z_THRESHOLD}: {z_pass}/{len(cells)} (need >= {MIN_CELLS_PASS})",
        f"- Pooled mean z: {pooled_mean_z:+.6f} (need in [{ -POOLED_Z_LIMIT}, {POOLED_Z_LIMIT}])",
        f"- Outcome: {outcome}",
        f"- Hypothesis supported: {hypothesis}",
        ""
    ]
    bias = "no measurable Fourier bias relative to random symmetric sets" if hypothesis else "a measurable deviation"
    lines += [
        "",
        "## Conclusion",
        f"The small-x step sets show {bias}; outcome={outcome}.",
    ]
    with open("REPORT.md", "w") as f:
        f.write("\n".join(lines) + "\n")

    # ---- final machine-readable line -----------------------------------
    print(f"ECDLP_RESULT_JSON: {json.dumps({'ok': True, 'outcome': outcome, 'hypothesis_supported': bool(hypothesis), 'z_pass': z_pass, 'pooled_mean_z': pooled_mean_z})}")


if __name__ == "__main__":
    main()
