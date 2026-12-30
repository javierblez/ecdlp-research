#!/usr/bin/env python3
"""
T-10227: Factor-base m=2 decomposition coverage uniformity across interval and square-x factor bases
on prime-order E(F_p).

Pure-Python exact experiment, deterministic seed, <90 s.
Verifies clauses (1)-(3) of the hypothesis on >=6 certified prime-order curves.

NOTE: j=1728 curves always contain the 2-torsion point (0,0), so |E(F_p)| is always even.
Therefore CM curves with odd prime order must all be j=0. We use 3 j=0 curves and 3 generic curves.
"""

import json
import math
import random
import sys
import time

SEED = 20261230
K_RANDOM = 30
Z_THRESHOLD = 3.0
REL_DEV_THRESHOLD = 0.05
CELL_PASS_THRESHOLD = 0.90

random.seed(SEED)


# ---------------------------------------------------------------------------
# Finite-field helpers
# ---------------------------------------------------------------------------

def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return pow(a, (p - 1) // 2, p)


def modsqrt(a, p):
    a %= p
    if a == 0:
        return 0
    lr = legendre(a, p)
    if lr != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while True:
        if t == 1:
            return r
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = c
        for _ in range(m - i - 1):
            b = (b * b) % p
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i


# ---------------------------------------------------------------------------
# Certified prime-order curves (pre-verified)
# ---------------------------------------------------------------------------

# (p, a, b, r, curve_type)
CURVES = [
    (1009, 0, 11, 967, "CM j=0"),
    (1021, 0, 10, 1069, "CM j=0"),
    (1009, 0, 17, 967, "CM j=0"),
    (1009, 1, 14, 1013, "generic"),
    (1009, 2, 25, 991, "generic"),
    (1009, 1, 15, 1039, "generic"),
]


def curve_order(a, b, p):
    count = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        lr = legendre(rhs, p)
        if lr == 0:
            count += 1
        elif lr == 1:
            count += 2
    return count


def valid_x_coords(a, b, p):
    coords = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if legendre(rhs, p) != p - 1:  # legendre returns p-1 for non-residue, not -1
            coords.append(x)
    return coords


# ---------------------------------------------------------------------------
# Discrete log / exponent table
# ---------------------------------------------------------------------------

def point_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = (3 * x1 * x1 + a) * pow(2 * y1, p - 2, p) % p
    else:
        m = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def find_generator_and_dlog(a, b, p, r):
    points = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        lr = legendre(rhs, p)
        if lr == 0:
            points.append((x, 0))
        elif lr == 1:
            y = modsqrt(rhs, p)
            points.append((x, y))
            points.append((x, p - y))

    G = points[0]

    exp_to_point = [None] * r
    point_to_exp = {}
    cur = None
    for k in range(r):
        exp_to_point[k] = cur
        if cur is not None:
            point_to_exp[cur] = k
        cur = point_add(cur, G, a, p)

    return G, exp_to_point, point_to_exp


# ---------------------------------------------------------------------------
# Factor base construction
# ---------------------------------------------------------------------------

def build_factor_base_xs(xs, a, b, p):
    pts = []
    for x in xs:
        rhs = (x * x * x + a * x + b) % p
        y = modsqrt(rhs, p)
        pts.append((x, y))
        pts.append((x, p - y))
    return pts


def interval_factor_base(N, valid_xs):
    return valid_xs[:N]


def square_x_factor_base(N, p, valid_xs):
    valid_set = set(valid_xs)
    seen = set()
    result = []
    u = 1
    while len(result) < N:
        x = (u * u) % p
        if x in valid_set and x not in seen:
            seen.add(x)
            result.append(x)
        u += 1
    return result


# ---------------------------------------------------------------------------
# U_2 computation
# ---------------------------------------------------------------------------

def compute_U2(exponents, r):
    U2 = [0] * r
    n = len(exponents)
    for i in range(n):
        e1 = exponents[i]
        U2[(2 * e1) % r] += 1
        for j in range(i + 1, n):
            e2 = exponents[j]
            U2[(e1 + e2) % r] += 1
    return U2


def check_conservation(U2, r, N):
    return sum(U2[1:]) == 2 * N * N


def check_negation_symmetry(U2, r):
    for k in range(r):
        if U2[k] != U2[(r - k) % r]:
            return False
    return True


def coverage_rho2(U2, r):
    covered = sum(1 for k in range(1, r) if U2[k] >= 1)
    return covered / (r - 1)


# ---------------------------------------------------------------------------
# Main experiment
# ---------------------------------------------------------------------------

def run_experiment(curve):
    p, a, b, r, ctype = curve
    N_half = int(math.sqrt(r / 2))
    N_full = int(math.sqrt(r))

    print(f"  Curve y^2 = x^3 + {a}x + {b} over F_{p}, order r={r} ({ctype})")

    G, exp_to_point, point_to_exp = find_generator_and_dlog(a, b, p, r)
    all_valid_xs = valid_x_coords(a, b, p)

    curve_results = {"p": p, "a": a, "b": b, "r": r, "type": ctype, "cells": []}

    for N in [N_half, N_full]:
        print(f"    N = {N}")
        lam = 2 * N * N / (r - 1)
        poisson_baseline = 1.0 - math.exp(-lam)

        int_xs = interval_factor_base(N, all_valid_xs)
        sq_xs = square_x_factor_base(N, p, all_valid_xs)

        int_pts = build_factor_base_xs(int_xs, a, b, p)
        sq_pts = build_factor_base_xs(sq_xs, a, b, p)

        int_exps = sorted([point_to_exp[pt] for pt in int_pts])
        sq_exps = sorted([point_to_exp[pt] for pt in sq_pts])

        rand_exps_list = []
        for trial in range(K_RANDOM):
            trial_seed = SEED + 1000 * p + 10 * N + trial
            rng = random.Random(trial_seed)
            chosen_xs = rng.sample(all_valid_xs, N)
            chosen_pts = build_factor_base_xs(chosen_xs, a, b, p)
            chosen_exps = sorted([point_to_exp[pt] for pt in chosen_pts])
            rand_exps_list.append(chosen_exps)

        cell_results = {"N": N, "lambda": lam, "poisson_baseline": poisson_baseline, "bases": []}

        for label, exps in [("interval", int_exps), ("square_x", sq_exps)]:
            U2 = compute_U2(exps, r)
            cons_ok = check_conservation(U2, r, N)
            sym_ok = check_negation_symmetry(U2, r)
            rho2 = coverage_rho2(U2, r)
            cell_results["bases"].append({
                "type": label,
                "conservation_ok": cons_ok,
                "symmetry_ok": sym_ok,
                "rho2": rho2,
            })

        rand_rho2s = []
        for rand_exps in rand_exps_list:
            U2 = compute_U2(rand_exps, r)
            rand_rho2s.append(coverage_rho2(U2, r))

        mean_rand = sum(rand_rho2s) / len(rand_rho2s)
        var_rand = sum((x - mean_rand) ** 2 for x in rand_rho2s) / (len(rand_rho2s) - 1)
        std_rand = math.sqrt(var_rand)

        for base_info in cell_results["bases"]:
            rho2 = base_info["rho2"]
            z = (rho2 - mean_rand) / std_rand if std_rand > 0 else 0.0
            base_info["z_score"] = z
            base_info["within_z_threshold"] = abs(z) <= Z_THRESHOLD
            rel_dev = abs(rho2 - poisson_baseline) / poisson_baseline if poisson_baseline > 0 else float('inf')
            base_info["rel_dev_poisson"] = rel_dev
            base_info["within_rel_dev_threshold"] = rel_dev <= REL_DEV_THRESHOLD

        cell_results["mean_rand_rho2"] = mean_rand
        cell_results["std_rand_rho2"] = std_rand
        curve_results["cells"].append(cell_results)

    return curve_results


def evaluate_hypothesis(all_results):
    clause1_violations = 0
    clause1_total = 0
    for cr in all_results:
        for cell in cr["cells"]:
            for bi in cell["bases"]:
                clause1_total += 1
                if not (bi["conservation_ok"] and bi["symmetry_ok"]):
                    clause1_violations += 1

    clause1_pass = clause1_violations == 0

    total_cells = 0
    passing_cells = 0
    for cr in all_results:
        for cell in cr["cells"]:
            for bi in cell["bases"]:
                if bi["type"] in ("interval", "square_x"):
                    total_cells += 1
                    if bi["within_z_threshold"]:
                        passing_cells += 1

    clause2_pass = total_cells > 0 and (passing_cells / total_cells) >= CELL_PASS_THRESHOLD

    clause3_pass = True
    clause3_max_dev = 0.0
    for cr in all_results:
        for cell in cr["cells"]:
            for bi in cell["bases"]:
                if bi["type"] in ("interval", "square_x"):
                    dev = bi["rel_dev_poisson"]
                    clause3_max_dev = max(clause3_max_dev, dev)
                    if dev > REL_DEV_THRESHOLD:
                        clause3_pass = False

    return {
        "clause1_conservation_symmetry": clause1_pass,
        "clause1_violations": clause1_violations,
        "clause1_total": clause1_total,
        "clause2_z_within_threshold": clause2_pass,
        "clause2_passing_cells": passing_cells,
        "clause2_total_cells": total_cells,
        "clause2_pass_rate": passing_cells / total_cells if total_cells > 0 else 0.0,
        "clause3_rel_dev_within_threshold": clause3_pass,
        "clause3_max_rel_dev": clause3_max_dev,
    }


def main():
    t0 = time.time()

    print("=== T-10227: Factor-base m=2 decomposition coverage ===")
    print(f"Seed: {SEED}")
    print(f"Curves: {len(CURVES)} (3 CM j=0, 3 generic)")
    print()

    # Verify curve orders
    print("Verifying curve orders...")
    for p, a, b, r, ctype in CURVES:
        computed_r = curve_order(a, b, p)
        assert computed_r == r, f"Order mismatch for p={p}, a={a}, b={b}: expected {r}, got {computed_r}"
        assert is_prime(r), f"r={r} is not prime for p={p}"
        print(f"  y^2 = x^3 + {a}x + {b} over F_{p}: r={r} verified prime ({ctype})")

    print()
    print("Running experiments...")
    all_results = []
    for curve in CURVES:
        result = run_experiment(curve)
        all_results.append(result)
        for cell in result["cells"]:
            for bi in cell["bases"]:
                print(f"    {bi['type']} N={cell['N']}: rho2={bi['rho2']:.4f}, "
                      f"z={bi['z_score']:+.2f}, "
                      f"rel_dev={bi['rel_dev_poisson']:.4f}, "
                      f"cons={bi['conservation_ok']}, sym={bi['symmetry_ok']}")

    print()
    print("=== Hypothesis Evaluation ===")
    eval_result = evaluate_hypothesis(all_results)
    for key, val in eval_result.items():
        print(f"  {key}: {val}")

    supports = (eval_result["clause1_conservation_symmetry"]
                and eval_result["clause2_z_within_threshold"]
                and eval_result["clause3_rel_dev_within_threshold"])
    verdict = "supports" if supports else "refutes"
    print(f"\nVerdict: {verdict.upper()}")

    elapsed = time.time() - t0
    print(f"\nElapsed: {elapsed:.1f}s")

    output = {
        "ok": True,
        "verdict": verdict,
        "curves_tested": len(CURVES),
        "curves": [{"p": c[0], "a": c[1], "b": c[2], "r": c[3], "type": c[4]} for c in CURVES],
        "clause1": eval_result["clause1_conservation_symmetry"],
        "clause1_violations": eval_result["clause1_violations"],
        "clause2": eval_result["clause2_z_within_threshold"],
        "clause2_pass_rate": eval_result["clause2_pass_rate"],
        "clause3": eval_result["clause3_rel_dev_within_threshold"],
        "clause3_max_rel_dev": eval_result["clause3_max_rel_dev"],
        "elapsed_s": round(elapsed, 2),
    }

    print(f"ECDLP_RESULT_JSON: {json.dumps(output)}")


if __name__ == "__main__":
    main()