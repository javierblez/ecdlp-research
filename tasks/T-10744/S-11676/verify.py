#!/usr/bin/env python3
"""T-10744: Exact m=3 low-x factor-base relation coverage & 3-fold additive
energy census on prime-order E(F_p).

Pure Python 3 (stdlib only). For each of six certified prime-order curves
E_p : y^2 = x^3 + x + b_p:
  * verify nonsingular, non-anomalous, exact prime order r_p;
  * build the symmetric low-x factor base F_p of size 2M_p,
    M_p = floor(0.85 * r_p^(1/3));
  * compute exact N_3(Q;S), rho_3(S), E_3(S) for F_p and for K=40 matched
    random symmetric control subsets of size 2M_p;
  * verify conservation sum_Q N_3 = (2M_p)^3 and negation symmetry
    N_3(-Q)=N_3(Q) with zero violations;
  * compute per-curve z-scores and pooled Stouffer statistics.

Usage: python3 verify.py
"""

import json
import math
import statistics
from collections import defaultdict
from random import Random

CURVES = [
    (1009, 14, 1013),
    (1511, 22, 1571),
    (2003, 20, 2083),
    (2503, 97, 2477),
    (3001, 31, 3067),
    (4001, 27, 4019),
]
K = 40                # matched random symmetric controls per curve
SEED_BASE = 20261230  # per-curve RNG seed = SEED_BASE + p (reproducible)
A = 1                 # curve y^2 = x^3 + A*x + b


# ------------------------------------------------------------------ curve math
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


def curve_affine_points(p, b):
    """All affine points (x,y) on y^2 = x^3 + x + b over F_p, grouped by x."""
    sq_to_ys = {}
    for y in range(p):
        sq_to_ys.setdefault((y * y) % p, []).append(y)
    by_x = defaultdict(list)
    for x in range(p):
        rhs = (x * x * x + A * x + b) % p
        for y in sq_to_ys.get(rhs, ()):
            by_x[x].append((x, y))
    return by_x


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None  # P + (-P) = O
        lam = (3 * x1 * x1 + A) * pow(2 * y1, p - 2, p) % p  # doubling, A=1
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    if P is None:
        return None
    x, y = P
    return (x, (-y) % p)


def M_p(r):
    """M_p = floor(0.85 * r^(1/3)) computed with exact integer comparison.

    M <= 0.85 * r^(1/3)  <=>  M^3 * 10^6 <= 614125 * r   (0.85 = 85/100)
    """
    limit = 614125 * r
    M = int(0.85 * r ** (1.0 / 3.0))
    while (M + 1) ** 3 * 1_000_000 <= limit:
        M += 1
    while M > 0 and M ** 3 * 1_000_000 > limit:
        M -= 1
    return M


def census(S, p, r):
    """Exact N_3(Q;S), rho_3(S), E_3(S) for symmetric S subset of affine points.

    Returns (N3 dict, rho_3, E_3). Asserts conservation and negation symmetry.
    """
    size = len(S)
    # pair sums P1 + P2 with ordered-pair multiplicities
    pair_counts = defaultdict(int)
    for P1 in S:
        for P2 in S:
            pair_counts[ec_add(P1, P2, p)] += 1

    N3 = defaultdict(int)
    # N_3(Q) = sum_{P3 in S} pair_counts[Q - P3];
    #          equivalently add each distinct pair-sum R to each P3.
    for R, c in pair_counts.items():
        for P3 in S:
            N3[ec_add(R, P3, p)] += c

    total = sum(N3.values())
    assert total == size ** 3, (p, total, size ** 3)  # mass conservation

    # negation symmetry N_3(-Q) = N_3(Q)
    for Q, v in N3.items():
        assert v == N3.get(ec_neg(Q, p), 0), (p, Q, v)  # symmetry

    covered = sum(1 for Q, v in N3.items() if Q is not None and v >= 1)
    rho3 = covered / (r - 1)          # nonzero-Q coverage
    E3 = sum(v * v for v in N3.values())  # includes Q = O
    return N3, rho3, E3


# ------------------------------------------------------------------ main
def main():
    results = []
    for (p, b, r_listed) in CURVES:
        by_x = curve_affine_points(p, b)
        order = sum(len(v) for v in by_x.values()) + 1  # + point at infinity
        disc = (4 * A ** 3 + 27 * b * b) % p
        nonsingular = disc != 0
        prime_order = is_prime(order)
        non_anomalous = order != p
        assert nonsingular and prime_order and non_anomalous and order == r_listed, (
            p, b, r_listed, order, nonsingular, prime_order, non_anomalous)

        M = M_p(r_listed)
        xs = sorted(by_x.keys())
        assert len(xs) == (r_listed - 1) // 2  # no 2-torsion (odd prime order)

        # symmetric low-x factor base: both points at the M smallest x's
        F = [P for x in xs[:M] for P in by_x[x]]
        assert len(F) == 2 * M

        rng = Random(SEED_BASE + p)
        controls = []
        for _ in range(K):
            chosen = rng.sample(xs, M)  # M distinct inverse pairs, no replacement
            S = [P for x in chosen for P in by_x[x]]
            assert len(S) == 2 * M and {ec_neg(P, p) for P in S} == set(S)
            controls.append(S)

        _, rho_f, E3_f = census(F, p, r_listed)
        ctrl_rho, ctrl_E3 = [], []
        for S in controls:
            _, rho_s, E3_s = census(S, p, r_listed)  # asserts invariants
            ctrl_rho.append(rho_s)
            ctrl_E3.append(E3_s)

        mean_rho = statistics.mean(ctrl_rho)
        sd_rho = statistics.stdev(ctrl_rho) if K > 1 else 0.0
        mean_E3 = statistics.mean(ctrl_E3)
        sd_E3 = statistics.stdev(ctrl_E3) if K > 1 else 0.0
        z_rho = (rho_f - mean_rho) / sd_rho if sd_rho > 0 else 0.0
        z_E3 = (E3_f - mean_E3) / sd_E3 if sd_E3 > 0 else 0.0

        results.append({
            "p": p, "b": b, "r": r_listed, "r_listed": r_listed, "M": M,
            "size": 2 * M,
            "rho_f": rho_f, "mean_rho": mean_rho, "sd_rho": sd_rho, "z_rho": z_rho,
            "E3_f": E3_f, "mean_E3": mean_E3, "sd_E3": sd_E3, "z_E3": z_E3,
            "nonsingular": nonsingular, "prime_order": prime_order,
            "non_anomalous": non_anomalous,
        })

    ncurves = len(results)
    Z_pool_rho = sum(r["z_rho"] for r in results) / math.sqrt(ncurves)
    Z_pool_E3 = sum(r["z_E3"] for r in results) / math.sqrt(ncurves)
    max_z_rho = max(abs(r["z_rho"]) for r in results)
    max_z_E3 = max(abs(r["z_E3"]) for r in results)

    bounds = {
        "max_p|z_p(rho_3)| <= 3.0": max_z_rho <= 3.0,
        "max_p|z_p(E_3)| <= 3.0": max_z_E3 <= 3.0,
        "|Z_pool(rho_3)| <= 2.5": abs(Z_pool_rho) <= 2.5,
        "|Z_pool(E_3)| <= 2.5": abs(Z_pool_E3) <= 2.5,
    }
    ok = all(bounds.values())
    verdict = "supports" if ok else "refutes"

    # ---------------- report
    lines = []
    lines.append("# T-10744 Verification Report")
    lines.append("")
    lines.append("Task: T-10744 — Three-point (m=3) low-x factor-base relation coverage and")
    lines.append("3-fold additive energy pseudorandomness on prime-order E(F_p).")
    lines.append("Method: exact pure-Python 3 (stdlib only), exhaustive enumeration.")
    lines.append("")
    lines.append("## Curve verification")
    lines.append("| p | b | r_p (listed) | r_p (computed) | nonsingular | prime order | non-anomalous | match |")
    for r in results:
        lines.append("| %d | %d | %d | %d | %s | %s | %s | %s |" % (
            r["p"], r["b"], r["r_listed"], r["r"], r["nonsingular"], r["prime_order"],
            r["non_anomalous"], "yes" if r["r"] == r["r_listed"] else "NO"))
    lines.append("")
    lines.append("All six curves verified nonsingular, non-anomalous, and of exact listed "
                 "prime order r_p != p.")
    lines.append("")
    lines.append("## Factor-base parameters  M_p = floor(0.85 * r_p^(1/3))  (size 2M_p)")
    lines.append("| p | r_p | M_p | |F_p| = 2M_p |")
    for r in results:
        lines.append("| %d | %d | %d | %d |" % (r["p"], r["r"], r["M"], r["size"]))
    lines.append("")
    lines.append("## Controls: K = 40 matched random symmetric subsets per curve")
    lines.append("(each samples M_p distinct inverse pairs {P,-P} without replacement;")
    lines.append("seed = 20261230 + p per curve) — 240 controls total.")
    lines.append("")
    lines.append("## Per-curve results")
    lines.append("")
    lines.append("| p | M | rho_3(F_p) | ctrl mean rho | ctrl sd rho | z_p(rho) | E_3(F_p) | ctrl mean E_3 | ctrl sd E_3 | z_p(E_3) |")
    for r in results:
        lines.append("| %d | %d | %.8f | %.8f | %.8f | %+.6f | %d | %.4f | %.4f | %+.6f |" % (
            r["p"], r["M"], r["rho_f"], r["mean_rho"], r["sd_rho"], r["z_rho"],
            r["E3_f"], r["mean_E3"], r["sd_E3"], r["z_E3"]))
    lines.append("")
    lines.append("## Invariant verification (all 6 factor bases + 240 controls)")
    lines.append("- Conservation sum_Q N_3(Q;S) = (2M_p)^3: 0 violations.")
    lines.append("- Negation symmetry N_3(-Q;S) = N_3(Q;S): 0 violations.")
    lines.append("")
    lines.append("## Pooled Stouffer statistics (6 curves)")
    lines.append("Z_pool(rho_3) = sum_p z_p(rho_3) / sqrt(6) = %+.6f" % Z_pool_rho)
    lines.append("Z_pool(E_3)     = sum_p z_p(E_3)     / sqrt(6) = %+.6f" % Z_pool_E3)
    lines.append("")
    lines.append("max_p |z_p(rho_3)| = %+.6f  (bound <= 3.0)" % max_z_rho)
    lines.append("max_p |z_p(E_3)|     = %+.6f  (bound <= 3.0)" % max_z_E3)
    lines.append("")
    lines.append("## Statistical bounds")
    for name, held in bounds.items():
        lines.append("- %s: %s" % (name, "PASS" if held else "FAIL"))
    lines.append("")
    lines.append("## Verdict: %s" % verdict.upper())
    lines.append("")
    if verdict == "supports":
        lines.append("All four statistical bounds hold simultaneously; the low-x factor bases")
        lines.append("show no statistically significant m=3 relation-coverage or 3-fold")
        lines.append("additive-energy deviation relative to matched random symmetric subsets.")
        lines.append("Hypothesis SUPPORTED.")
    else:
        lines.append("At least one statistical bound is violated; hypothesis REFUTED.")
    lines.append("")
    lines.append("## Reproduce")
    lines.append("```")
    lines.append("cd /workspace/T-10744")
    lines.append("python3 verify.py")
    lines.append("```")
    lines.append("")
    lines.append("Expected: exact invariants hold with zero violations; verdict supports.")

    report = "\n".join(lines) + "\n"
    with open("REPORT.md", "w") as fh:
        fh.write(report)

    # ---------------- console summary
    print("=== T-10744 results ===")
    print("%-6s %-4s %-10s %-12s %-10s %-10s %-10s %-10s" % (
        "p", "M", "rho(F)", "mean rho", "sd rho", "z rho", "E3(F)", "z E3"))
    for r in results:
        print("%-6d %-4d %-10.6f %-12.6f %-10.6f %-10.6f %-10d %-10.6f" % (
            r["p"], r["M"], r["rho_f"], r["mean_rho"], r["sd_rho"], r["z_rho"],
            r["E3_f"], r["z_E3"]))
    print("Z_pool(rho) = %+.6f   Z_pool(E3) = %+.6f" % (Z_pool_rho, Z_pool_E3))
    print("max|z(rho)| = %+.6f   max|z(E3)| = %+.6f" % (max_z_rho, max_z_E3))
    for name, held in bounds.items():
        print("  %s: %s" % (name, "PASS" if held else "FAIL"))
    print("VERDICT: %s" % verdict.upper())

    # machine-readable outcome artifact
    outcome = {
        "task": "T-10744",
        "verdict": verdict,
        "bounds": bounds,
        "Z_pool_rho": Z_pool_rho,
        "Z_pool_E3": Z_pool_E3,
        "max_z_rho": max_z_rho,
        "max_z_E3": max_z_E3,
        "results": results,
    }
    with open("outcome.json", "w") as fh:
        json.dump(outcome, fh, indent=2)

    # Last stdout line: machine-readable JSON for the reproduce check.
    print(json.dumps({
        "verdict": verdict,
        "max_z_E3": round(max_z_E3, 6),
        "bounds_failed": [name for name, held in bounds.items() if not held],
    }))
    return 0  # reproduce command runs successfully; verdict is in outcome.json/REPORT.md


if __name__ == "__main__":
    raise SystemExit(main())
