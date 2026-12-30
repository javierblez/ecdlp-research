#!/usr/bin/env python3
"""
T-10221: Short-relation lattice uniformity of smallest-x points on prime-order curves E/F_p
Pure stdlib. Target <90s.
"""

import json
import math
import random
from fractions import Fraction
from math import gcd, isqrt, gamma, pi, sqrt

# ============================================================
# Elliptic Curve arithmetic over F_p: y^2 = x^3 + ax + b
# ============================================================

def ec_add(P, Q, p, a):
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


def ec_mul(k, P, p, a):
    if k == 0:
        return None
    if k < 0:
        k = -k
        P = (P[0], (-P[1]) % p)
    result = None
    addend = P
    while k:
        if k & 1:
            result = ec_add(result, addend, p, a)
        addend = ec_add(addend, addend, p, a)
        k >>= 1
    return result


def bsgs_dlog(target, base, p, a, order):
    if order is None or order <= 0 or base is None:
        return None
    if target is None:
        return 0 % order
    m = isqrt(order) + 1
    table = {}
    jb = None
    for j in range(m):
        table[jb] = j
        if jb is None:
            jb = base
        else:
            jb = ec_add(jb, base, p, a)
    m_times_base = ec_mul(m, base, p, a)
    gamma = target
    for i in range(m):
        if gamma in table:
            j = table[gamma]
            k = i * m + j
            if k <= order:
                R = ec_mul(k, base, p, a)
                if R == target:
                    return k % order
        neg_m = m_times_base[0], (-m_times_base[1]) % p if m_times_base else None
        gamma = ec_add(gamma, neg_m, p, a) if gamma else ec_add(None, neg_m, p, a)
    return None


# ============================================================
# LLL (exact-integer, delta=3/4) - FIXED Lovasz condition
# ============================================================

def lll_reduce_rows(rows, delta=Fraction(3, 4)):
    n = len(rows)
    if n == 0:
        return []
    d = len(rows[0])
    B = [[Fraction(x) for x in row] for row in rows]
    B_star = [list(row) for row in B]
    mu = [[Fraction(0)] * n for _ in range(n)]
    delta_val = delta  # 3/4

    k = 1
    while k < n:
        for j in range(k):
            num = sum(B[k][i] * B_star[j][i] for i in range(d))
            denom = sum(B_star[j][i] * B_star[j][i] for i in range(d))
            mu[k][j] = num / denom if denom != 0 else Fraction(0)
        Bk = list(B[k])
        for j in range(k):
            coef = mu[k][j]
            if coef != 0:
                for i in range(d):
                    Bk[i] -= coef * B_star[j][i]
        B_star[k] = Bk
        norm_k_sq = sum(bi * bi for bi in B_star[k])
        norm_k1_sq = sum(bi * bi for bi in B_star[k - 1])
        mu_km1 = mu[k][k - 1]
        # Lovasz condition: ||b_k*||^2 >= (delta - mu[k][k-1]^2) * ||b_{k-1}*||^2
        # Swap if: ||b_k*||^2 < (delta - mu_km1^2) * ||b_{k-1}*||^2
        if norm_k_sq < (delta_val - mu_km1 * mu_km1) * norm_k1_sq:
            B[k], B[k - 1] = B[k - 1], B[k]
            k = max(k - 1, 1)
        else:
            k += 1
    return [[int(bi) for bi in row] for row in B]


# ============================================================
# Construct d x d basis B from discrete logs a_1..a_d
# ============================================================

def construct_basis(a_vals, r):
    d = len(a_vals)
    a1_inv = pow(a_vals[0], -1, r)
    B = []
    row1 = [0] * d
    row1[0] = r
    B.append(row1)
    for i in range(1, d):
        ai = a_vals[i]
        ci = (-ai * a1_inv) % r
        row = [0] * d
        row[0] = ci
        row[i] = 1
        B.append(row)
    return B


# ============================================================
# Gaussian heuristic GH(d, r)
# ============================================================

def gaussian_heuristic(d, r):
    return (pi ** (-0.5)) * (gamma(d / 2 + 1) ** (1.0 / d)) * (r ** (1.0 / d))


# ============================================================
# Hardcoded prime-order curves: (p, a, b, G, r)
# All with p in [1009, 8009], r = |E(F_p)| prime
# ============================================================

CURVES = [
    (8009, 1, 64, (0, 8), 8009),
    (8009, 1, 77, (32, 29), 7919),
    (8009, 1, 78, (129, 22), 7993),
    (8009, 1, 94, (13, 48), 8009),
    (8009, 1, 101, (4, 13), 7949),
    (8009, 1, 112, (62, 79), 8059),
]

# Verify [r]G = O for all curves
for p, a, b, G, r in CURVES:
    R = ec_mul(r, G, p, a)
    assert R is None, f"[r]G != O for curve p={p}, G={G}"


# ============================================================
# Main experiment
# ============================================================

def main():
    random.seed(42)
    all_z_scores = []

    results = {
        "ok": True,
        "curves_tested": len(CURVES),
        "d_values": [4, 6, 8],
        "cells": [],
        "pooled_z": None,
    }

    for curve_idx, (p, a_curve, b, G, r) in enumerate(CURVES):
        print(f"\nCurve {curve_idx + 1}: p={p}, a={a_curve}, b={b}, G={G}, r={r}")

        # Count affine points with y <= (p-1)/2
        aff_points = []
        for x in range(p):
            v = (x ** 3 + a_curve * x + b) % p
            ys = []
            if v == 0:
                ys.append(0)
            else:
                for y in range(p):
                    if (y * y) % p == v:
                        ys.append(y)
            for y in ys:
                if y <= (p - 1) // 2:
                    aff_points.append((x, y))
            # Add negative y if different and within bound
            for y in ys:
                neg_y = (-y) % p
                if neg_y != y and neg_y <= (p - 1) // 2:
                    aff_points.append((x, neg_y))
        # Sort and dedup
        aff_points.sort(key=lambda pt: (pt[0], pt[1]))
        seen = set()
        unique_aff = []
        for pt in aff_points:
            if pt not in seen:
                seen.add(pt)
                unique_aff.append(pt)
        aff_points = unique_aff
        print(f"  Affine points with y <= (p-1)/2: {len(aff_points)}")

        for d in [4, 6, 8]:
            if d > len(aff_points):
                print(f"  d={d}: not enough points ({len(aff_points)} available)")
                continue

            points_d = aff_points[:d]
            print(f"  d={d}: {len(points_d)} points")

            # P1 = first point; compute a_i = log_{P1}(P_i) mod r
            P1 = points_d[0]
            a_vals = []
            log_ok = True
            for i in range(1, d):
                Pi = points_d[i]
                k = bsgs_dlog(Pi, P1, p, a_curve, r)
                if k is None:
                    print(f"  BSGS failed for P{i+1}")
                    log_ok = False
                    break
                a_vals.append(k)
            if not log_ok:
                continue

            # a_1 = 1, a_2..a_d from BSGS
            a_full = [1 % r] + a_vals

            # Build basis B and verify |det(B)| = r
            B = construct_basis(a_full, r)
            n = len(B)
            # Compute determinant using Fraction Gaussian elimination
            M_frac = [[Fraction(B[i][j]) for j in range(n)] for i in range(n)]
            det_val = Fraction(1)
            singular = False
            for col in range(n):
                if M_frac[col][col] == 0:
                    for row in range(col + 1, n):
                        if M_frac[row][col] != 0:
                            M_frac[col], M_frac[row] = M_frac[row], M_frac[col]
                            det_val = -det_val
                            break
                    if M_frac[col][col] == 0:
                        singular = True
                        break
                det_val *= M_frac[col][col]
                for row in range(col + 1, n):
                    if M_frac[row][col] != 0:
                        factor = M_frac[row][col] / M_frac[col][col]
                        for j in range(col, n):
                            M_frac[row][j] -= factor * M_frac[col][j]
            if singular:
                print(f"  Skipping: singular basis")
                continue
            detB = det_val
            if detB != r:
                print(f"  Skipping: |det(B)|={detB} != r={r}")
                continue

            # Run exact-integer LLL (delta=3/4) with FIXED Lovasz condition
            print(f"  Running LLL...")
            B_reduced = lll_reduce_rows(B, delta=Fraction(3, 4))
            b1 = B_reduced[0]
            b1_norm = sqrt(sum(x * x for x in b1))

            # Verify group relation: sum_{i=1}^d b_{1,i} * P_i = O
            total = None
            for i in range(d):
                bi = b1[i]
                Pi = points_d[i]
                if bi == 0:
                    continue
                if bi < 0:
                    neg_Pi = (Pi[0], (-Pi[1]) % p)
                    scaled = ec_mul(-bi, neg_Pi, p, a_curve)
                else:
                    scaled = ec_mul(bi, Pi, p, a_curve)
                if scaled is None:
                    continue
                total = ec_add(total, scaled, p, a_curve) if total else scaled
            relation_ok = (total is None)

            # Hermite bound check: ||b1||_2 <= 2^((d-1)/4) * r^(1/d)
            hermit_bound = (2 ** ((d - 1) / 4)) * (r ** (1.0 / d))
            hermit_ok = b1_norm <= hermit_bound + 1e-10

            # Gaussian heuristic and normalized length
            gh = gaussian_heuristic(d, r)
            normalized = b1_norm / gh if gh != 0 else float('inf')

            # Compare against 50 seeded random nonzero d-tuples in (Z/rZ)^d
            random.seed(42 + curve_idx * 1000 + d)
            random_z_scores_trial = []
            for trial in range(50):
                while True:
                    rand_tuple = [random.randint(1, r - 1) for _ in range(d)]
                    if rand_tuple[0] != 0:
                        break
                B_rand = construct_basis(rand_tuple, r)
                B_rand_red = lll_reduce_rows(B_rand, delta=Fraction(3, 4))
                b1_rand = B_rand_red[0]
                b1_rand_norm = sqrt(sum(x * x for x in b1_rand))
                gh_rand = gaussian_heuristic(d, r)
                norm_gh = b1_rand_norm / gh_rand if gh_rand != 0 else float('inf')
                random_z_scores_trial.append(norm_gh)

            mean_rand = sum(random_z_scores_trial) / len(random_z_scores_trial)
            sd_rand = math.sqrt(sum((z - mean_rand) ** 2 for z in random_z_scores_trial) / len(random_z_scores_trial))
            z_cell = (normalized - mean_rand) / sd_rand if sd_rand > 0 else 0
            all_z_scores.append(z_cell)

            # Store cell result
            results["cells"].append({
                "curve": curve_idx + 1,
                "p": p,
                "d": d,
                "r": r,
                "b1_norm": float(b1_norm),
                "gh": float(gh),
                "normalized": float(normalized),
                "z_score": float(z_cell),
                "relation_valid": bool(relation_ok),
                "hermit_valid": bool(hermit_ok),
                "det_valid": bool(detB == r),
            })
            print(f"  d={d}: z={z_cell:.4f} (actual={normalized:.4f}, mean_r={mean_rand:.4f}, sd={sd_rand:.4f})")

    # Pooled z-statistic (Stouffer's method)
    n = len(all_z_scores)
    if n > 0:
        sum_z = sum(all_z_scores)
        pooled_z = sum_z / math.sqrt(n)
        results["pooled_z"] = float(pooled_z)
        results["pooled_z_abs"] = abs(pooled_z)
        print(f"\nPooled z-statistic: {pooled_z:.4f} (|z|={abs(pooled_z):.4f})")
        print(f"Cells: {n}, supports uniformity if |z|<=2.5: {abs(pooled_z) <= 2.5}")
    else:
        print("\nNo cells computed!")

    # Output JSON result
    print("\n" + "=" * 50)
    print("FINAL RESULTS")
    print("=" * 50)
    print(json.dumps(results, indent=2))
    print(f"ECDLP_RESULT_JSON: {json.dumps(results)}")

    return 0


if __name__ == "__main__":
    main()
