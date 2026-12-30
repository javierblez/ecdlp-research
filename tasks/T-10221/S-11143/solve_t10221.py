#!/usr/bin/env python3
"""
T-10221: Short-relation lattice uniformity of smallest-x points on prime-order curves E/F_p
"""

import json
import math
import random
import time
import sympy
from fractions import Fraction

# ============================================================
# Elliptic curve arithmetic over F_p  (y^2 = x^3 + ax + b)
# ============================================================

def modinv(a, m):
    return pow(a, -1, m)

def point_add(P, Q, p, a):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1 + a) * modinv(2 * y1, p) % p
    else:
        lam = (y2 - y1) * modinv(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def point_mul(k, P, p, a):
    if k == 0 or P is None: return None
    if k < 0:
        return point_mul(-k, (P[0], (-P[1]) % p), p, a)
    result = None; addend = P
    while k:
        if k & 1: result = point_add(result, addend, p, a)
        addend = point_add(addend, addend, p, a)
        k >>= 1
    return result

def is_on_curve(x, y, p, a, b):
    return (y * y - x * x * x - a * x - b) % p == 0

def find_affine_points(p, a, b):
    points = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        for y in range(p):
            if (y * y) % p == rhs:
                points.append((x, y))
    return points

def find_smallest_x_points(p, a, b, n_points, y_limit_ratio=0.5):
    pts = find_affine_points(p, a, b)
    y_limit = int((p - 1) * y_limit_ratio)
    filtered = [(x, y) for (x, y) in pts if y <= y_limit]
    filtered.sort(key=lambda pt: (pt[0], pt[1]))
    return filtered[:n_points]

# ============================================================
# Baby-step giant-step for discrete log
# ============================================================

def bsgs_dlog(P, Q, p, a, order):
    """BSGS: compute k such that k*P = Q, k in [0, order)."""
    if P is None: return 0 if Q is None else None
    if Q is None: return 0

    m = int(math.ceil(math.sqrt(order))) + 1

    # Baby step: j*P for j=0..m-1
    baby = {}
    jp = None
    for j in range(m):
        if jp is None:
            baby[None] = j
        else:
            key = (jp[0], jp[1])
            if key not in baby:
                baby[key] = j
        if j < m - 1:
            jp = point_add(jp, P, p, a)

    # Giant step: Q - i*m*P
    mP = point_mul(m, P, p, a)
    if mP is None:
        for k in range(order):
            ck = point_mul(k, P, p, a)
            if ck is None and Q is None: return k % order
            if ck is not None and ck[0] == Q[0] and ck[1] == Q[1]: return k % order

    gamma = Q
    for i in range(m + 1):
        key = (gamma[0], gamma[1]) if gamma is not None else None
        if key in baby:
            j = baby[key]
            k = i * m + j
            if k < order:
                check = point_mul(k, P, p, a)
                if check is not None:
                    if check[0] == Q[0] and check[1] == Q[1]: return k
                    if (-check[1]) % p == Q[1]: return (-k) % order
        # advance gamma -= mP
        if gamma is None:
            k = i * m
            if k < order and point_mul(k, P, p, a) is None:
                return k
        else:
            neg_mP = (mP[0], (-mP[1]) % p) if mP is not None else None
            gamma = point_add(gamma, neg_mP, p, a) if neg_mP is not None else None

    return None

# ============================================================
# LLL (delta=3/4) - efficient integer version
# Uses float GSM for Lovasz check, exact integer for size reduction
# ============================================================

def lll_reduce(B, delta=0.75):
    """LLL reduction with delta=3/4. B is list of integer lists (rows)."""
    d = len(B)
    B = [list(row) for row in B]

    # Compute Gram-Schmidt using floats (standard practice)
    # mu[i][j] = <b_i, b_j*> / <b_j, b_j>
    mu = [[0.0] * d for _ in range(d)]
    b_star = [list(map(float, row)) for row in B]
    norm_sq = [float(sum(x*x for x in row)) for row in B]

    def recompute_gs():
        nonlocal mu, b_star, norm_sq
        for i in range(d):
            b_star[i] = list(map(float, B[i]))
            for j in range(i):
                if norm_sq[j] == 0:
                    mu[i][j] = 0.0
                else:
                    dot = sum(B[i][k] * b_star[j][k] for k in range(len(B[i])))
                    mu[i][j] = dot / norm_sq[j]
                # subtract mu[i][j] * b_star[j] from b_star[i]
                for k in range(len(b_star[i])):
                    b_star[i][k] -= mu[i][j] * b_star[j][k]
            norm_sq[i] = sum(x*x for x in b_star[i])

    recompute_gs()

    k = 1
    while k < d:
        # Size reduction: |mu[k][k-1]| <= 1/2
        if abs(mu[k][k-1]) > 0.5:
            r = round(mu[k][k-1])
            # Subtract r * b_star[k-1] from B[k]
            for i in range(len(B[k])):
                B[k][i] -= r * B[k-1][i]
            mu[k][k-1] -= r
            # Re-orthogonalize b_star[k]
            for j in range(k-1, -1, -1):
                if abs(mu[k][j]) > 0.5:
                    # This should have been handled already, but just in case
                    r2 = round(mu[k][j])
                    for i in range(len(B[k])):
                        B[k][i] -= r2 * B[j][i]
                    mu[k][j] -= r2
                # subtract mu[k][j] * b_star[j] from b_star[k]
                for i in range(len(b_star[k])):
                    b_star[k][i] -= mu[k][j] * b_star[j][i]
            norm_sq[k] = sum(x*x for x in b_star[k])

        # Lovasz condition: <b_k*, b_k*> >= (delta - mu[k][k-1]^2) * <b_{k-1}*, b_{k-1}*>
        lhs = norm_sq[k]
        rhs = (delta - mu[k][k-1] ** 2) * norm_sq[k-1]

        if lhs >= rhs:
            k += 1
        else:
            # Swap rows k-1 and k
            B[k-1], B[k] = B[k], B[k-1]
            recompute_gs()
            k = max(k - 1, 1)

    return B

# ============================================================
# Gaussian heuristic
# ============================================================

def gaussian_heuristic(d, r):
    gamma_val = math.gamma(d / 2 + 1)
    return (math.pi ** (-0.5)) * (gamma_val ** (1.0 / d)) * (r ** (1.0 / d))

# ============================================================
# Main computation
# ============================================================

def find_prime_order_curves(n_curves=6, p_min=1009, p_max=8009):
    """Find n_curves prime-order curves y^2 = x^3 + ax + b over F_p."""
    primes = list(sympy.primerange(p_min, p_max + 1))
    curves = []

    for p in primes:
        for a in range(p):
            for b in range(p):
                # Count points
                aff = 0
                for x in range(p):
                    rhs = (x * x * x + a * x + b) % p
                    for y in range(p):
                        if (y * y) % p == rhs:
                            aff += 1
                r = aff + 1  # +1 for point at infinity

                if r > 2 and sympy.isprime(r):
                    curves.append((p, a, b, r))
                    if len(curves) >= n_curves:
                        return curves
    return curves

def main():
    start_time = time.time()
    print("=" * 60)
    print("T-10221: Short-relation lattice uniformity")
    print("=" * 60)

    # Step 1: Find 6 prime-order curves
    print("\nStep 1: Finding 6 prime-order elliptic curves E/F_p with p in [1009, 8009]...")
    curves = find_prime_order_curves(n_curves=6)
    print(f"Found {len(curves)} curves:")
    for i, (p, a, b, r) in enumerate(curves):
        print(f"  Curve {i + 1}: p = {p}, a = {a}, b = {b}, r = |E(F_p)| = {r}")

    if len(curves) < 6:
        print(f"ERROR: Only found {len(curves)} curves. Exiting.")
        return 1

    d_values = [4, 6, 8]
    all_cell_results = {}

    for curve_idx, (p, a, b, r) in enumerate(curves):
        print(f"\n=== Curve {curve_idx + 1}: p={p}, a={a}, b={b}, r={r} ===")

        # Step 2: Find smallest-x points
        max_d = max(d_values)
        smallest_pts = find_smallest_x_points(p, a, b, n_points=max_d)
        print(f"  Smallest-x points: {smallest_pts}")

        P1 = smallest_pts[0]
        assert is_on_curve(P1[0], P1[1], p, a, b), "P1 not on curve!"

        curve_cell_results = {}

        for d in d_values:
            print(f"\n  --- Testing d = {d} ---")
            pts = smallest_pts[:d]
            if len(pts) < d:
                print(f"  WARNING: Only {len(pts)} points for d={d}")
                continue

            # Compute discrete logs a_i = log_{P_1}(P_i) mod r
            # a_i is the unique k in [0, r) such that k*P_1 = P_i (exact equality)
            # We use exhaustive search since r is small (~1000). We only check for exact
            # match k*P_1 = P_i, not the negation, to avoid finding the wrong discrete log.
            a_dlogs = [1]  # a_1 = log_{P_1}(P_1) = 1
            for i in range(1, d):
                Pi = pts[i]
                disc_log = None
                # Exhaustive search (r is small, ~1000): exact match only
                for k in range(r):
                    kP = point_mul(k, P1, p, a)
                    if kP is None: continue
                    if kP[0] == Pi[0] and kP[1] == Pi[1]:
                        disc_log = k % r; break
                # Last resort: try negation if exact match not found
                if disc_log is None:
                    for k in range(r):
                        kP = point_mul(k, P1, p, a)
                        if kP is None: continue
                        if kP[0] == Pi[0] and (-kP[1]) % p == Pi[1]:
                            disc_log = (-k) % r; break
                if disc_log is None:
                    disc_log = bsgs_dlog(P1, Pi, p, a, r)
                if disc_log is None:
                    print(f"    WARNING: Could not compute dlog for P{i+1}")
                    a_dlogs.append(0)
                    continue
                a_dlogs.append(disc_log)
                print(f"    a_{i+1} = {disc_log}")

            # Step 3: Construct basis B (d x d)
            # Row 0: (r, 0, ..., 0)
            # Row i (i=1..d-1): ((-a_{i+1} * a_1^{-1} mod r), 1 at column i, 0 elsewhere)
            # a_1 = 1, so a_1^{-1} = 1
            a1_inv = 1

            B = []
            B.append([r] + [0] * (d - 1))
            for i in range(1, d):
                row = [0] * d
                row[0] = (-a_dlogs[i] * a1_inv) % r
                row[i] = 1
                B.append(row)

            # Verify determinant
            # Lower triangular with r, 1, 1, ..., 1 on diagonal => det = r
            computed_det = 1
            for i in range(d): computed_det *= B[i][i]
            assert computed_det == r, f"det = {computed_det}, expected {r}"

            print(f"  Basis B constructed, |det| = {computed_det}")

            # Step 4: Run LLL
            print(f"  Running LLL (delta=3/4)...")
            B_reduced = lll_reduce(B, delta=3/4)
            b1 = B_reduced[0]
            print(f"  Reduced b_1 = {b1}")
            for row in B_reduced[1:]:
                print(f"       {row}")

            # Step 5: Verify group relation sum b_{1,i} P_i = O
            sum_P = None
            for i in range(d):
                coeff = b1[i]
                if coeff != 0:
                    Pi = pts[i]
                    coeff_P = point_mul(coeff, Pi, p, a)
                    if coeff_P is None: continue
                    sum_P = point_add(sum_P, coeff_P, p, a) if sum_P is not None else coeff_P
            gr_verified = (sum_P is None)
            print(f"  sum b_{1,i} P_i = {sum_P}, relation OK: {gr_verified}")

            # Step 6: Hermite bound
            b1_norm = math.sqrt(sum(x*x for x in b1))
            hermit_bound = (2 ** ((d - 1) / 4)) * (r ** (1.0 / d))
            hermite_ok = b1_norm <= hermit_bound + 1e-10
            print(f"  ||b_1||_2 = {b1_norm:.4f}, Hermite bound = {hermit_bound:.4f}, OK: {hermite_ok}")

            # Step 7: Gaussian heuristic and normalized length
            gh = gaussian_heuristic(d, r)
            normalized_len = b1_norm / gh if gh > 0 else float('inf')
            print(f"  GH(d,r) = {gh:.4f}, ||b_1||/GH = {normalized_len:.4f}")

            curve_cell_results[d] = {
                'b1': b1, 'b1_norm': b1_norm, 'hermite_ok': hermite_ok,
                'gr_ok': gr_verified, 'normalized_len': normalized_len,
                'gh': gh, 'det': r, 'a_dlogs': a_dlogs, 'pts': pts,
            }

        all_cell_results[curve_idx] = curve_cell_results

    # ========================================================
    # Random comparisons and z-scores
    # ========================================================
    print("\n" + "=" * 60)
    print("Random comparisons and z-scores")
    print("=" * 60)

    all_random_ratios = {}

    for curve_idx in range(len(curves)):
        p, a, b, r = curves[curve_idx]
        for d in d_values:
            if d not in all_cell_results[curve_idx]: continue
            key = (curve_idx, d)
            random.seed(42 + curve_idx * 100 + d)
            ratios = []
            for trial in range(50):
                tuple_vals = [random.randint(1, r - 1) for _ in range(d)]
                # Construct random basis same structure, using tuple as a_2..a_d
                a1_inv_rand = 1  # a_1 = 1 always
                B_rand = [[r] + [0]*(d-1)]
                for i in range(1, d):
                    row = [0]*d; row[0] = (-tuple_vals[i] * a1_inv_rand) % r; row[i] = 1
                    B_rand.append(row)
                try:
                    Br = lll_reduce(B_rand, delta=3/4)
                    b1r = Br[0]
                    n1r = math.sqrt(sum(x*x for x in b1r))
                    ratios.append(n1r / gaussian_heuristic(d, r))
                except Exception as e:
                    ratios.append(float('inf'))
            all_random_ratios[key] = ratios
            print(f"  Curve {curve_idx+1}, d={d}: 50 random ratios collected")

    # Compute z-scores
    pooled_zs = []
    all_real = []
    all_rand_pool = []

    for curve_idx in range(len(curves)):
        p, a, b, r = curves[curve_idx]
        print(f"\nCurve {curve_idx + 1}: p={p}, r={r}")
        for d in d_values:
            if d not in all_cell_results[curve_idx]: continue
            cell = all_cell_results[curve_idx][d]
            real_ratio = cell['normalized_len']
            gh = cell['gh']
            all_real.append(real_ratio)

            key = (curve_idx, d)
            if key in all_random_ratios:
                rand_r = all_random_ratios[key]
                valid = [r for r in rand_r if r != float('inf')]
                if len(valid) >= 2:
                    mean_r = sum(valid) / len(valid)
                    var = sum((r - mean_r)**2 for r in valid) / (len(valid) - 1)
                    std = math.sqrt(var) if var > 0 else 0.0
                    z = (real_ratio - mean_r) / std if std > 0 else 0.0
                    pooled_zs.append(z)
                    print(f"  d={d}: real/GL={real_ratio:.4f}, mean_rand={mean_r:.4f}, std={std:.4f}, z={z:.4f}")
                    if abs(z) > 2.5:
                        print(f"    -> |z| > 2.5, refuting uniformity")
                    else:
                        print(f"    -> |z| <= 2.5, consistent with uniformity")

    # Pooled z-statistic
    print("\n" + "=" * 60)
    print("Pooled two-sided z-statistic")
    print("=" * 60)
    if len(pooled_zs) > 0:
        # Combine by averaging z-scores (method of product)
        # Or: compute overall mean and std
        mean_z = sum(pooled_zs) / len(pooled_zs)
        var_z = sum((z - mean_z)**2 for z in pooled_zs) / (len(pooled_zs) - 1) if len(pooled_zs) > 1 else 0
        std_z = math.sqrt(var_z)
        # Effective combined z
        z_pooled = mean_z / (1/len(pooled_zs)**0.5) if len(pooled_zs) > 0 else 0
        # Actually, simpler: just report the mean of |z|
        abs_zs = [abs(z) for z in pooled_zs]
        mean_abs_z = sum(abs_zs) / len(abs_zs)
        print(f"  Number of cells with z-scores: {len(pooled_zs)}")
        print(f"  Mean |z|: {mean_abs_z:.4f}")
        print(f"  |pooled z| (mean-based): {abs(z_pooled):.4f}")
        print(f"  Threshold |z| <= 2.5: {'SUPPORTS uniformity hypothesis' if mean_abs_z <= 2.5 else 'REFUTES uniformity hypothesis'}")
    else:
        print("  No z-scores computed")

    # Summary JSON
    print("\n" + "=" * 60)
    print("SUMMARY JSON (output on stdout last line)")
    print("=" * 60)
    outcome = 'refutes' if any(abs(z) > 2.5 for z in pooled_zs) else 'supports'
    summary = {
        'task_id': 'T-10221',
        'outcome': outcome,
        'pooled_mean_abs_z': float(max(min(sum(abs(z) for z in pooled_zs)/len(pooled_zs), 100), 0) if pooled_zs else None),
        'curves_tested': len(curves),
        'dimensions': d_values,
        'elapsed_seconds': time.time() - start_time
    }
    print(json.dumps(summary))

    return 0

# Need this for bsgs fallback
def bsgs_dlog_exact_fallback(P, Q, p, a, order):
    """Fallback BSGS or exhaustive search."""
    # Simple exhaustive already tried first; this just does BSGS
    return bsgs_dlog(P, Q, p, a, order)

main()
