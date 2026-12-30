#!/usr/bin/env python3
"""
T-10224: Hybrid additive-group and field-coordinate character-sum uniformity on prime-order E(F_p)
"""

import json
import math
import random
import cmath
import time
import sympy


# ============================================================
# Elliptic Curve arithmetic over prime fields
# ============================================================

def modinv(a, p):
    a = a % p
    if a == 0:
        raise ValueError("Cannot invert 0")
    return pow(a, p - 2, p)


def point_double(P, a, p):
    if P is None:
        return None
    x1, y1 = P
    lam = (3 * x1 * x1 + a) * modinv(2 * y1, p) % p
    x3 = (lam * lam - 2 * x1) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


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
        return point_double(P, a, p)
    else:
        lam = (y2 - y1) * modinv(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def scalar_mult(k, P, a, p):
    if k == 0:
        return None
    if k < 0:
        k = -k
        P = (P[0], (-P[1]) % p)
    bits = []
    kk = k
    while kk > 0:
        bits.append(kk & 1)
        kk >>= 1
    bits.reverse()
    if not bits:
        return None
    result = None
    for bit in bits:
        result = point_double(result, a, p)
        if bit:
            result = point_add(result, P, a, p)
    return result


# ============================================================
# Count points on elliptic curve
# ============================================================

def count_points_brute(p, a, b):
    point_count = 0
    for x in range(p):
        x3_ax_b = (x * x * x + a * x + b) % p
        if x3_ax_b == 0:
            point_count += 1
        else:
            ls = pow(x3_ax_b, (p - 1) // 2, p)
            if ls == 1:
                point_count += 2
    return point_count + 1  # + point at infinity


# ============================================================
# Find prime-order curves
# ============================================================

def find_generator_on_curve(p, a, b, r):
    """Find a point on y^2 = x^3 + ax + b over F_p with order r."""
    for x in range(min(p, 200)):
        x3_ax_b = (x * x * x + a * x + b) % p
        if x3_ax_b == 0:
            return (x, 0)
        ls = pow(x3_ax_b, (p - 1) // 2, p)
        if ls == 1:
            if p % 4 == 3:
                sqrt = pow(x3_ax_b, (p + 1) // 4, p)
            else:
                # Simple sqrt attempt
                sqrt = pow(x3_ax_b, (p + 3) // 4, p) if p % 4 == 1 else None
                if sqrt * sqrt % p != x3_ax_b:
                    # Try Tonelli-Shanks lite
                    q = p - 1
                    s = 0
                    while q % 2 == 0:
                        q //= 2
                        s += 1
                    # Find a non-residue
                    for z in range(2, p):
                        if pow(z, (p - 1) // 2, p) == p - 1:
                            break
                    m = s
                    c = pow(z, q, p)
                    t = pow(x3_ax_b, q, p)
                    r_val = pow(x3_ax_b, (q + 1) // 2, p)
                    while t != 1:
                        i = 1
                        temp = (t * t) % p
                        while temp != 1:
                            temp = (temp * temp) % p
                            i += 1
                        b = (c * c) % p
                        m = i
                        c = (b * c) % p
                        t = (t * b) % p
                        r_val = (r_val * b) % p
                    sqrt = r_val
            return (x, sqrt)
    return None


def find_prime_order_curves(min_p=503, max_p=1999, num_curves=8):
    curves = []
    primes = list(sympy.primerange(min_p, max_p + 1))
    print(f"  Testing {len(primes)} primes in [{min_p}, {max_p}]...")

    for p in primes:
        if len(curves) >= num_curves:
            break
        for a in range(p):
            if len(curves) >= num_curves:
                break
            for b in range(p):
                disc = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
                if disc == 0:
                    continue
                total_points = count_points_brute(p, a, b)
                r = total_points
                if sympy.isprime(r) and r != p and r > 2:
                    G = find_generator_on_curve(p, a, b, r)
                    if G is not None:
                        curves.append({'p': p, 'a': a, 'b': b, 'r': r, 'G': G})
                    break
    return curves


# ============================================================
# Character sum computation
# ============================================================

def compute_character_sums(c_values, r, x_vals_half, p):
    S_dict = {}
    base_peaks = {}
    half_range = (r - 1) // 2

    # Build full x_vals using negation symmetry: x((r-n)G) = x(nG)
    x_vals_full = [0] * (r + 1)
    for i in range(min(len(x_vals_half), half_range)):
        x_vals_full[i + 1] = x_vals_half[i]
    for n in range(half_range + 1, r):
        mirror = r - n
        if 1 <= mirror <= half_range:
            x_vals_full[n] = x_vals_full[mirror]

    for c in c_values:
        S_vals = {}
        for k in range(r):
            S = 0j
            for n in range(1, r):
                x_nG = x_vals_full[n]
                term = cmath.exp(2j * math.pi * (c * x_nG / p + k * n / r))
                S += term
            S_vals[k] = S
        S_dict[c] = S_vals

        max_abs = 0
        for k in range(1, half_range + 1):
            if k in S_vals:
                abs_val = abs(S_vals[k])
                if abs_val > max_abs:
                    max_abs = abs_val
        base_peaks[c] = max_abs / math.sqrt(r) if r > 0 else 0

    return S_dict, base_peaks, x_vals_full


# ============================================================
# Negation-symmetric permutation generation
# ============================================================

def generate_negation_symmetric_perm(x_vals):
    n = len(x_vals)
    result = list(x_vals)
    for i in range(n // 2):
        j = n - 1 - i
        if random.random() < 0.5:
            result[i], result[j] = result[j], result[i]
    return result


# ============================================================
# Z-score computation
# ============================================================

def compute_z_scores_Mc_vs_permutations(M_Ec_obs, x_vals_half, c, p, r, B=20):
    half_range = (r - 1) // 2
    null_peaks = []

    for b in range(B):
        perm_x_vals = generate_negation_symmetric_perm(x_vals_half)

        # Build permuted full x list
        perm_x_full = [0] * (r + 1)
        for i in range(min(len(perm_x_vals), half_range)):
            perm_x_full[i + 1] = perm_x_vals[i]
        for n in range(half_range + 1, r):
            mirror = r - n
            if 1 <= mirror <= half_range:
                perm_x_full[n] = perm_x_full[mirror]

        # Compute S_perm(k)
        S_perm_vals = {}
        for k in range(r):
            S_perm = 0j
            for n in range(1, r):
                x_perm = perm_x_full[n]
                term = cmath.exp(2j * math.pi * (c * x_perm / p + k * n / r))
                S_perm += term
            S_perm_vals[k] = S_perm

        max_abs = 0
        for k in range(1, half_range + 1):
            if k in S_perm_vals:
                abs_val = abs(S_perm_vals[k])
                if abs_val > max_abs:
                    max_abs = abs_val

        perm_M = max_abs / math.sqrt(r) if r > 0 else 0
        null_peaks.append(perm_M)

    mean_null = sum(null_peaks) / B if B > 0 else 0
    if B > 1:
        std_null = math.sqrt(sum((z - mean_null) ** 2 for z in null_peaks) / B)
    else:
        std_null = 0

    if std_null > 0:
        z_score = (M_Ec_obs - mean_null) / std_null
    else:
        z_score = 0.0

    return z_score, mean_null, std_null


# ============================================================
# Main workflow
# ============================================================

def main():
    print("=" * 70)
    print("T-10224: Hybrid additive-group and field-coordinate character-sum uniformity")
    print("=" * 70)

    start_total = time.time()

    # Step 1: Find 8 prime-order non-anomalous curves
    print("\n[1/5] Finding 8 prime-order non-anomalous curves with p in [503, 1999]...")
    curves = find_prime_order_curves(min_p=503, max_p=1999, num_curves=8)

    if len(curves) < 8:
        print(f"! Only found {len(curves)} curves, trying extended search to p=2003...")
        curves = find_prime_order_curves(min_p=503, max_p=2003, num_curves=8)

    print(f"  Found {len(curves)} prime-order curves (need 8)")

    if len(curves) < 8:
        print("! ERROR: Could not find 8 prime-order curves. Exiting.")
        return

    # Step 2: Process each curve
    print("\n[2/5] Computing character sums and verifying identities...")

    c_values = [1, 2, 3]
    B = 20

    all_curve_results = []

    for curve_idx, curve in enumerate(curves[:8]):
        p = curve['p']
        a = curve['a']
        b = curve['b']
        r = curve['r']
        G = curve.get('G')

        print(f"  Curve {curve_idx + 1}: p={p}, a={a}, b={b}, r={r}")
        if G:
            print(f"    Generator G = {G}")

        half_range = (r - 1) // 2

        # Precompute x(nG) for n = 1, ..., half_range
        x_vals_half = []
        for n in range(1, half_range + 1):
            nG = scalar_mult(n, G, a, p)
            if nG is not None:
                x_vals_half.append(nG[0])
            else:
                x_vals_half.append(0)
        while len(x_vals_half) < half_range:
            x_vals_half.append(0)

        print(f"    x_vals_half: {len(x_vals_half)} values (expected: {half_range})")

        # Compute character sums
        print(f"    Computing character sums for c in {c_values}...")
        S_dict, base_peaks, x_vals_full = compute_character_sums(c_values, r, x_vals_half, p)

        # Verify identities and compute z-scores
        curve_cell_results = []

        for c in c_values:
            S_vals = S_dict[c]

            parseval_sum = sum(abs(S) ** 2 for S in S_vals.values())
            parseval_ok = abs(parseval_sum - r * (r - 1)) < 1e-3

            symmetry_ok = True
            for k in range(1, r):
                if abs(S_vals[k] - S_vals[(r - k) % r]) > 1e-7:
                    symmetry_ok = False
                    break

            S0 = S_vals.get(0, 0j)
            weil_bound_ok = abs(S0) <= 3 * math.sqrt(p) + 1e-9

            print(f"      c={c}: Computing z-scores against {B} permutations...")
            z_score, mean_null, std_null = compute_z_scores_Mc_vs_permutations(
                base_peaks[c], x_vals_half, c, p, r, B
            )

            cell_result = {
                'curve_idx': curve_idx + 1,
                'p': p,
                'c': c,
                'r': r,
                'parseval_sum': float(parseval_sum),
                'parseval_ok': parseval_ok,
                'symmetry_ok': symmetry_ok,
                'weil_bound_ok': weil_bound_ok,
                'M_E_c': float(base_peaks[c]),
                'mean_null': float(mean_null),
                'std_null': float(std_null),
                'z_score': float(z_score),
            }
            curve_cell_results.append(cell_result)

            print(f"        M(E,c)={base_peaks[c]:.4f}, z={z_score:.4f}")
            print(f"        Parseval={parseval_ok}, Sym={symmetry_ok}, Weil={weil_bound_ok}")

        all_curve_results.append({
            'curve': curve,
            'curve_cell_results': curve_cell_results
        })

    # Step 3: Summarize and check hypothesis
    print("\n[3/5] Summarizing results and checking hypothesis...")

    cells_with_z_le_3 = 0
    all_z_scores = []
    all_parseval_ok = True
    all_symmetry_ok = True
    all_weil_bound_ok = True

    for result in all_curve_results:
        for cell in result['curve_cell_results']:
            z = abs(cell['z_score'])
            if z <= 3.0:
                cells_with_z_le_3 += 1
            all_z_scores.append(cell['z_score'])

            if not cell['parseval_ok']:
                all_parseval_ok = False
            if not cell['symmetry_ok']:
                all_symmetry_ok = False
            if not cell['weil_bound_ok']:
                all_weil_bound_ok = False

    total_cells = len(all_z_scores)
    pooled_mean_z = sum(all_z_scores) / total_cells if total_cells > 0 else 0
    in_mean_range = -0.75 <= pooled_mean_z <= 0.75

    hypothesis_supported = (cells_with_z_le_3 >= 22) and in_mean_range and all_parseval_ok and all_symmetry_ok and all_weil_bound_ok

    print(f"  Total cells: {total_cells}")
    print(f"  Cells with |z| <= 3.0: {cells_with_z_le_3} of {total_cells}")
    print(f"  Pooled mean z-score: {pooled_mean_z:.4f}")
    print(f"  Pooled mean in [-0.75, +0.75]: {in_mean_range}")
    print(f"  Parseval identity holds: {all_parseval_ok}")
    print(f"  Negation symmetry holds: {all_symmetry_ok}")
    print(f"  Weil bound holds: {all_weil_bound_ok}")
    print(f"  Hypothesis supported: {hypothesis_supported}")

    # Step 4: Write results report
    print("\n[4/5] Writing results report...")

    report = {
        'task_id': 'T-10224',
        'total_curves_tested': len(all_curve_results),
        'curves_analyzed': len(all_curve_results),
        'hypothesis_supported': hypothesis_supported,
        'cells_with_z_le_3': cells_with_z_le_3,
        'total_cells': total_cells,
        'pooled_mean_z': float(pooled_mean_z),
        'per_curve': [],
        'global_checks': {
            'parseval_identity': all_parseval_ok,
            'negation_symmetry': all_symmetry_ok,
            'weil_bound': all_weil_bound_ok,
        }
    }

    for result in all_curve_results:
        curve_entry = {
            'p': result['curve']['p'],
            'a': result['curve']['a'],
            'b': result['curve']['b'],
            'r': result['curve']['r'],
            'G': result['curve'].get('G', None),
            'cells': []
        }
        for cell in result['curve_cell_results']:
            curve_entry['cells'].append({
                'c': cell['c'],
                'M_E_c': cell['M_E_c'],
                'z_score': cell['z_score'],
                'parseval_ok': cell['parseval_ok'],
                'symmetry_ok': cell['symmetry_ok'],
                'weil_bound_ok': cell['weil_bound_ok'],
            })
        report['per_curve'].append(curve_entry)

    with open('/workspace/T-10224/results.json', 'w') as f:
        json.dump(report, f, indent=2)

    print("  Results written to /workspace/T-10224/results.json")

    # Step 5: Final summary
    print("\n" + "=" * 70)
    print("FINAL SUMMARY")
    print("=" * 70)
    print(f"Curves analyzed: {len(all_curve_results)}")
    print(f"Total curve-character cells: {total_cells}")
    print(f"Cells with |z| <= 3.0: {cells_with_z_le_3} of {total_cells}")
    print(f"Pooled mean z-score: {pooled_mean_z:.4f}")
    print(f"  Requirement: >= 22 of 24 cells with |z| <= 3.0: {cells_with_z_le_3 >= 22}")
    print(f"  Requirement: pooled mean in [-0.75, +0.75]: {in_mean_range}")
    print(f"Parseval identity verified: {all_parseval_ok}")
    print(f"Negation symmetry verified: {all_symmetry_ok}")
    print(f"Weil bound verified: {all_weil_bound_ok}")
    print(f"Hypothesis SUPPORTED: {hypothesis_supported}")
    print("=" * 70)

    end_total = time.time()
    print(f"\nTotal computation time: {end_total - start_total:.1f} seconds")

    
    # Output JSON result for ecdlp validation before return
    import json as _json_ecdlp
    result_output = {
        "task_id": "T-10224",
        "hypothesis_supported": hypothesis_supported,
        "total_curves_analyzed": len(all_curve_results) if 'all_curve_results' in dir() else 0,
        "total_cells": total_cells,
        "cells_with_z_le_3": cells_with_z_le_3,
        "pooled_mean_z": pooled_mean_z
    }
    print(f"ECDLP_RESULT_JSON: {_json_ecdlp.dumps(result_output)}")

    return hypothesis_supported


if __name__ == "__main__":
    main()

