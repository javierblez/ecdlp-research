#!/usr/bin/env python3
"""
T-10224: Hybrid additive-group and field-coordinate character-sum uniformity on prime-order E(F_p)

Optimized version with precomputed x-coordinates for efficiency.
"""

import math
import cmath
import random
import json
import time

import gmpy2


# ============================================================
# Elliptic Curve Arithmetic over F_p: y^2 = x^3 + ax + b
# ============================================================

def modinv(a, p):
    """Modular inverse using gmpy2 or pow fallback."""
    try:
        return int(gmpy2.invert(a, p))
    except Exception:
        return pow(a, p - 2, p)


def point_add(P, Q, a, p):
    """Add two points on y^2 = x^3 + ax + b over F_p."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 != y2:
            return None
        return point_double(P, a, p)
    lam = (y2 - y1) * modinv(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def point_double(P, a, p):
    """Double a point on y^2 = x^3 + ax + b over F_p."""
    if P is None:
        return None
    x1, y1 = P
    if y1 == 0:
        return None
    lam = (3 * x1 * x1 + a) * modinv(2 * y1, p) % p
    x3 = (lam * lam - 2 * x1) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def scalar_mult(k, P, a, p):
    """Scalar multiplication using double-and-add."""
    if k == 0 or P is None:
        return None
    if k < 0:
        k = -k
        P = (P[0], (-P[1]) % p)
    result = None
    addend = P
    while k:
        if k & 1:
            result = point_add(result, addend, a, p)
        addend = point_double(addend, a, p)
        k >>= 1
    return result


def count_curve_points(a, b, p):
    """Count points on y^2 = x^3 + ax + b over F_p by brute force."""
    count = 1  # point at infinity
    for x in range(p):
        x3_ax_b = (x ** 3 + a * x + b) % p
        if x3_ax_b == 0:
            count += 1
        else:
            ls = pow(x3_ax_b, (p - 1) // 2, p)
            if ls == 1:
                count += 2
    return count


def find_points_on_curve(a, b, p):
    """Find all points on y^2 = x^3 + ax + b over F_p."""
    points = []
    for x in range(p):
        x3_ax_b = (x ** 3 + a * x + b) % p
        if x3_ax_b == 0:
            points.append((x, 0))
        else:
            ls = pow(x3_ax_b, (p - 1) // 2, p)
            if ls == 1:
                for y in range(p):
                    if (y * y) % p == x3_ax_b:
                        points.append((x, y))
                        break
    return points


def compute_curve_order_and_generator(a, b, p):
    """Compute curve order and find a generator."""
    N = count_curve_points(a, b, p)
    r = N
    if r == p or not gmpy2.is_prime(r):
        return None, None
    points = find_points_on_curve(a, b, p)
    if not points:
        return None, None
    for G in points:
        rG = scalar_mult(r, G, a, p)
        if rG is None or rG == (None,):
            return r, G
    return None, None


def find_prime_order_curves_smart(p_min=503, p_max=1999, num_curves=8):
    """Find prime-order non-anomalous curves y^2 = x^3 + ax + b over F_p."""
    curves = []
    for p in range(p_min, p_max + 1):
        if not gmpy2.is_prime(p):
            continue
        found_for_p = False
        for a in range(p):
            if found_for_p:
                break
            for b in range(p):
                r, G = compute_curve_order_and_generator(a, b, p)
                if r is not None and G is not None:
                    rG = scalar_mult(r, G, a, p)
                    if rG is None or rG == (None,):
                        curves.append((p, a, b, r, G))
                        found_for_p = True
                        break
        if len(curves) >= num_curves:
            break
    return curves


# ============================================================
# Hybrid Character Sum
# ============================================================

def compute_character_sums(c, x_seq, r):
    """
    Compute S(c, k) for k = 0, ..., r-1 given the x-sequence.
    
    x_seq[n] = x((n+1)G) for n = 0, ..., r-1 (i.e., x(1G), ..., x(r-1G))
    
    S(c, k) = sum_{n=1}^{r-1} exp(2πi (c*x(nG)/p + k*n/r))
    
    Note: We skip n=0 (point at infinity) and n=r (same as n=0).
    The sequence x_seq has length r-1, corresponding to n=1,...,r-1.
    """
    S_vals = []
    inv_r = 1.0 / r
    p_val = None  # we'll get this from outside or pass it
    
    for k in range(r):
        total = complex(0, 0)
        for n in range(1, r):
            # x_seq index: n-1 (since n goes 1..r-1)
            x_nG = x_seq[n - 1]
            term1 = c * x_nG * inv_r  # Wait, this is wrong
            # term1 should be c*x(nG)/p, not c*x(nG)/r
            # I need p (the field characteristic)
            # Let me restructure
            pass
    
    return S_vals


def compute_character_sums_v2(c, x_seq, p, r):
    """
    Compute S(c, k) for k = 0, ..., r-1 given the x-sequence.
    
    x_seq[n] = x((n+1)G) for n = 0, ..., r-2 (i.e., x(1G), ..., x(r-1G))
    
    S(c, k) = sum_{n=1}^{r-1} exp(2πi (c*x(nG)/p + k*n/r))
    """
    S_vals = []
    inv_r = 1.0 / r
    
    for k in range(r):
        total = complex(0, 0)
        for n in range(1, r):
            x_nG = x_seq[n - 1]  # x(nG)
            angle = 2 * math.pi * (c * x_nG / p + k * n * inv_r)
            total += cmath.exp(1j * angle)
        S_vals.append(total)
    
    return S_vals


# ============================================================
# Negation-Symmetric Permutation Model
# ============================================================

def build_full_x_sequence(permuted_half_x, half, r):
    """
    Build the full x-sequence for n = 1, ..., r-1 from the permuted half-values.
    
    The negation symmetry x(-P) = x(P) means x((r-n)G) = x(nG).
    So the full sequence is: v_1, v_2, ..., v_h, v_h, ..., v_1
    where h = half = (r-1)/2 and v_i = permuted_half_x[i-1].
    
    permuted_half_x has length half = (r-1)/2.
    The full sequence has length r-1 = 2*half for n = 1, ..., r-1.
    
    For n = 1, ..., half: use permuted_half_x[n-1]
    For n = half+1, ..., r-1: use permuted_half_x[r-n-1]  (since r-n ranges from half down to 1)
    
    Returns list of length r-1 for n = 1, ..., r-1.
    """
    full = []
    for n in range(1, r):
        if n <= half:
            full.append(permuted_half_x[n - 1])
        else:
            # n > half: use permuted_half_x[r-n-1]
            # r-n ranges from half down to 1
            full.append(permuted_half_x[r - n - 1])
    return full


# ============================================================
# Main computation
# ============================================================

def main():
    start_time = time.time()
    
    # Step 1: Find 8 prime-order non-anomalous curves
    print("=== Step 1: Finding 8 prime-order non-anomalous curves ===")
    curves = find_prime_order_curves_smart(503, 1999, 8)
    
    if len(curves) < 8:
        print(f"WARNING: Found only {len(curves)} curves, need 8")
    
    print(f"Found {len(curves)} curves:")
    for i, (p, a, b, r, G) in enumerate(curves):
        print(f"  Curve {i+1}: p={p}, a={a}, b={b}, r={r}, G={G}")
    
    # ============================================================
    # For each curve, compute character sums and analyze
    # ============================================================
    
    all_results = []
    
    for idx, (p, a, b, r, G) in enumerate(curves):
        print(f"\n=== Curve {idx+1}: p={p}, r={r} ===")
        
        # Verify r*G = O
        rG = scalar_mult(r, G, a, p)
        assert rG is None or rG == (None,), f"r*G != O! Got {rG}"
        print(f"  Verified: r*G = O")
        
        # Precompute x(nG) for n = 1, ..., r-1
        x_seq = []
        for n in range(1, r):
            nG = scalar_mult(n, G, a, p)
            assert nG is not None, f"scalar_mult({n}, G) returned None"
            x_seq.append(nG[0])  # affine x-coordinate
        
        half = (r - 1) // 2
        print(f"  Precomputed x(nG) for n=1,...,r-1 (half={half})")
        
        # The half x-values (for null model)
        x_half = x_seq[:half]  # x(1G), ..., x(hG)
        
        # Also compute the "standard" full sequence once
        # Full sequence: x_1, x_2, ..., x_h, x_h, ..., x_1 (by negation symmetry)
        standard_full = []
        for n in range(1, r):
            if n <= half:
                standard_full.append(x_seq[n - 1])
            else:
                idx = r - n
                standard_full.append(x_seq[idx - 1])
        
        # Compute character sums S(c, k) for c ∈ {1, 2, 3} and k = 0, ..., r-1
        print(f"  Computing character sums for c ∈ {{1, 2, 3}}...")
        
        curve_cell_results = []
        
        for c in [1, 2, 3]:
            print(f"    c={c}...")
            
            # Compute standard character sums
            S_vals = compute_character_sums_v2(c, x_seq, p, r)
            
            # Verify negation symmetry: S(c, r-k) = S(c, k)
            neg_sym_ok = True
            for k in range(1, r):
                if abs(S_vals[k] - S_vals[(r - k) % r]) > 1e-9:
                    neg_sym_ok = False
                    break
            print(f"      Negation symmetry: {'OK' if neg_sym_ok else 'FAIL'}")
            
            # Verify Parseval: sum_{k=0}^{r-1} |S(c, k)|^2 = r(r-1)
            parseval_sum = sum(abs(S) ** 2 for S in S_vals)
            parseval_target = r * (r - 1)
            parseval_ok = abs(parseval_sum - parseval_target) / parseval_target < 1e-9
            print(f"      Parseval: sum |S|^2 = {parseval_sum:.2f}, target = {parseval_target}, OK = {parseval_ok}")
            
            # Compute M(E, c) = max_{1≤k≤(r-1)/2} |S(c, k)| / √r
            M_vals = []
            for k in range(1, half + 1):
                M = abs(S_vals[k]) / math.sqrt(r)
                M_vals.append(M)
            M_E_c = max(M_vals) if M_vals else 0
            print(f"      M(E, c) = {M_E_c:.6f}")
            
            # Compute z-scores against 20 random negation-symmetric permutations
            B = 20
            print(f"      Computing null model with B={B} permutations...")
            
            null_peak_values = []
            
            for b_idx in range(B):
                # Create a random negation-symmetric permutation
                # Permute the half x-values
                permuted_half = x_half[:]
                # Use seeded randomization
                rng = random.Random(b_idx * 10000 + idx * 100 + c * 10 + 42)
                rng.shuffle(permuted_half)
                
                # Build the full x-sequence from the permuted half
                full_x = build_full_x_sequence(permuted_half, half, r)
                
                # Compute character sums with permuted x-sequence
                S_perm = compute_character_sums_v2_from_full(c, full_x, p, r)
                
                # Compute max |S(c, k)| / √r for k = 1, ..., half
                max_M = 0
                for k in range(half):
                    M = abs(S_perm[k]) / math.sqrt(r)
                    if M > max_M:
                        max_M = M
                null_peak_values.append(max_M)
            
            # Compute z-score
            null_arr = null_peak_values
            null_mean = sum(null_arr) / len(null_arr)
            null_std = math.sqrt(sum((x - null_mean) ** 2 for x in null_arr) / len(null_arr))
            
            z_score = (M_E_c - null_mean) / null_std if null_std > 0 else 0
            
            print(f"      Null model: mean = {null_mean:.6f}, std = {null_std:.6f}")
            print(f"      z-score = {z_score:.4f}")
            print(f"      Peak values: {null_arr}")
            
            curve_cell_results.append({
                'curve_idx': idx,
                'p': p,
                'r': r,
                'c': c,
                'M_E_c': M_E_c,
                'null_mean': null_mean,
                'null_std': null_std,
                'z_score': z_score,
                'parseval_ok': parseval_ok,
                'negation_sym_ok': neg_sym_ok,
            })
        
        all_results.append(curve_cell_results)
    
    # ============================================================
    # Summary and reporting
    # ============================================================
    
    print("\n\n" + "=" * 60)
    print("FINAL SUMMARY")
    print("=" * 60)
    
    # Compute pooled statistics
    all_z_scores = []
    all_M = []
    
    for curve_cells in all_results:
        for cell in curve_cells:
            all_z_scores.append(cell['z_score'])
            all_M.append(cell['M_E_c'])
    
    pooled_mean_z = sum(all_z_scores) / len(all_z_scores) if all_z_scores else 0
    pooled_std_z = math.sqrt(sum((z - pooled_mean_z) ** 2 for z in all_z_scores) / len(all_z_scores)) if all_z_scores else 0
    
    within_3 = sum(1 for z in all_z_scores if abs(z) <= 3.0)
    total_cells = len(all_z_scores)
    
    print(f"Total curve-character cells: {total_cells}")
    print(f"Cells with |z| ≤ 3.0: {within_3} ({100*within_3/total_cells:.1f}%)")
    print(f"Pooled mean z-score: {pooled_mean_z:.4f}")
    print(f"Pooled std z-score: {pooled_std_z:.4f}")
    hypothesis_check = (within_3 >= 22 and -0.75 <= pooled_mean_z <= 0.75)
    print(f"Hypothesis supported (|z|≤3 in ≥22/24 cells, pooled mean in [-0.75,0.75]): {hypothesis_check}")
    
    # Check Parseval across all cells
    all_parseval_ok = all(cell['parseval_ok'] for curve_cells in all_results for cell in curve_cells)
    all_negation_ok = all(cell['negation_sym_ok'] for curve_cells in all_results for cell in curve_cells)
    print(f"Parseval identity verified in all cells: {all_parseval_ok}")
    print(f"Negation symmetry verified in all cells: {all_negation_ok}")
    
    elapsed = time.time() - start_time
    print(f"\nTotal elapsed time: {elapsed:.1f} seconds")
    
    # Determine outcome
    hypothesis_supported = (within_3 >= 22 and -0.75 <= pooled_mean_z <= 0.75 and all_parseval_ok and all_negation_ok)
    print(f"\nFinal outcome: {'supports' if hypothesis_supported else 'refutes'} the hypothesis")
    
    return all_results


def compute_character_sums_v2_from_full(c, full_x, p, r):
    """Compute S(c, k) for k = 0, ..., r-1 from the full x-sequence."""
    S_vals = []
    inv_r = 1.0 / r
    
    for k in range(r):
        total = complex(0, 0)
        for n in range(1, r):
            x_nG = full_x[n - 1]  # x(nG) from permuted sequence
            angle = 2 * math.pi * (c * x_nG / p + k * n * inv_r)
            total += cmath.exp(1j * angle)
        S_vals.append(total)
    
    return S_vals


if __name__ == "__main__":
    results = main()