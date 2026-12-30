#!/usr/bin/env python3
"""
T-10418: Does the alpha=2.0 interval F_r-rank deficit recur on larger prime-order curves?

Exact Semaev S_3 census and F_r-rank comparison on six prime-order curves
p in {35023, 40009, 45007, 50021, 55009, 60013} at alpha=2.0 with C=60 controls.

Optimized O(k^2) pair-sum method for finding proper m=3 relations.
"""

import sys
import math
import random
import json
from typing import List, Tuple, Dict, Set, Optional

# Try to import sympy, fall back to simple implementations if needed
try:
    import sympy as sp
    HAVE_SYMPY = True
except ImportError:
    HAVE_SYMPY = False
    print("Warning: sympy not available, using fallback implementations", file=sys.stderr)


def is_prime(n: int) -> bool:
    """Check if n is prime."""
    if HAVE_SYMPY:
        return sp.isprime(n)
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0:
        return False
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def legendre_symbol(a: int, p: int) -> int:
    """Compute Legendre symbol (a/p). Returns 1, -1, or 0."""
    if a % p == 0:
        return 0
    ls = pow(a, (p - 1) // 2, p)
    if ls == p - 1:
        return -1
    return 1


def count_points(p: int, a: int, b: int) -> int:
    """Count points on y^2 = x^3 + a*x + b over F_p (including point at infinity)."""
    s = 0
    for x in range(p):
        val = (pow(x, 3, p) + a * x + b) % p
        if val == 0:
            s += 0
        else:
            s += legendre_symbol(val, p)
    return 1 + p + s  # +1 for point at infinity


def find_curve_params(p: int) -> Tuple[int, int]:
    """Find smallest b >= 1 such that 4 + 27*b^2 != 0 mod p and r = |E(F_p)| is prime != p.
    
    Curve: y^2 = x^3 + x + b (so a=1)
    Discriminant condition: 4*a^3 + 27*b^2 != 0 mod p => 4 + 27*b^2 != 0 mod p
    """
    a = 1
    for b in range(1, p):
        if (4 + 27 * b * b) % p == 0:
            continue
        r = count_points(p, a, b)
        if r != p and is_prime(r):
            return b, r
    raise ValueError(f"No suitable curve found for p={p}")


def tonelli_shanks(n: int, p: int) -> Optional[int]:
    """Find square root of n modulo p (p prime), or None if no root exists."""
    if n == 0:
        return 0
    if p == 2:
        return n
    if legendre_symbol(n, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    
    # Factor p-1 = q * 2^s with q odd
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    
    # Find a quadratic non-residue z
    z = 2
    while legendre_symbol(z, p) != -1:
        z += 1
    
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    
    while t != 1:
        # Find least i such that t^(2^i) = 1
        i = 0
        temp = t
        while temp != 1:
            temp = (temp * temp) % p
            i += 1
            if i == m:
                return None
        
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    
    return r


def get_points_for_x(x: int, a: int, b: int, p: int) -> List[Tuple[int, int]]:
    """Get all points (x, y) on the curve for a given x-coordinate."""
    val = (pow(x, 3, p) + a * x + b) % p
    if val == 0:
        return [(x, 0)]
    y = tonelli_shanks(val, p)
    if y is None:
        return []
    if y == 0:
        return [(x, 0)]
    y2 = p - y
    if y == y2:
        return [(x, y)]
    return [(x, y), (x, y2)]


def build_factor_base_interval(p: int, a: int, b: int, k: int) -> List[Tuple[int, int]]:
    """Build interval factor base: k smallest x-coordinates with their points."""
    points = []
    for x in range(p):
        pts = get_points_for_x(x, a, b, p)
        points.extend(pts)
        if len(points) >= k:
            break
    return points[:k]


def point_add(x1: int, y1: int, x2: int, y2: int, a: int, b: int, p: int) -> Optional[Tuple[int, int]]:
    """Add two points on elliptic curve y^2 = x^3 + a*x + b. Returns None for point at infinity."""
    if x1 == x2 and y1 == y2:
        # Point doubling
        if y1 == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, p - 2, p) % p
    else:
        if x1 == x2:
            return None  # Point at infinity
        lam = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
    
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def point_neg(x: int, y: int, p: int) -> Tuple[int, int]:
    """Negate a point."""
    return (x, (p - y) % p)


def find_proper_m3_relations(factor_base: List[Tuple[int, int]], a: int, b: int, p: int) -> List[Tuple[int, int, int]]:
    """Find all proper m=3 relations in the factor base using O(k^2) pair-sum lookup.
    
    For each pair of points (i, j), compute their sum. If the negated sum's
    x-coordinate is in the factor base with appropriate y, we have a relation.
    
    Returns list of (i, j, k) indices where i < j < k and the three points sum to zero.
    """
    n = len(factor_base)
    # Build x -> list of (index, y) mapping
    x_to_points = {}
    for idx, (x, y) in enumerate(factor_base):
        if x not in x_to_points:
            x_to_points[x] = []
        x_to_points[x].append((idx, y))
    
    relations = []
    seen = set()  # To avoid duplicates
    
    for i in range(n):
        xi, yi = factor_base[i]
        for j in range(i + 1, n):
            xj, yj = factor_base[j]
            
            # Sum of points i and j
            sum_pt = point_add(xi, yi, xj, yj, a, b, p)
            if sum_pt is None:
                # Point at infinity: need a point with x-coordinate = xi = xj and y = -yi - yj? 
                # Actually if sum is infinity, then P_i = -P_j, which means xi = xj and yi = -yj mod p
                # This would mean they are inverses, but we only have one point per (x,y) pair
                # Actually, factor base contains both (x,y) and (x,-y) if they exist
                continue
            
            x_sum, y_sum = sum_pt
            # We need -sum_pt to be in the factor base
            x_target = x_sum
            y_target = (p - y_sum) % p
            
            # Check if this point is in our factor base
            if x_target in x_to_points:
                for k_idx, yk in x_to_points[x_target]:
                    if k_idx <= j:  # Ensure i < j < k for canonical ordering
                        continue
                    if yk == y_target:
                        # Found a valid triple i < j < k
                        key = (i, j, k_idx)
                        if key not in seen:
                            seen.add(key)
                            relations.append(key)
    
    return relations


def build_relation_matrix(relations: List[Tuple[int, int, int]], factor_base_size: int) -> List[List[int]]:
    """Build relation matrix M over F_r where each relation gives a row with 1s at the three indices."""
    matrix = []
    for i, j, k in relations:
        row = [0] * factor_base_size
        row[i] = 1
        row[j] = 1
        row[k] = 1
        matrix.append(row)
    return matrix


def rank_f_r(matrix: List[List[int]], r: int) -> int:
    """Compute rank of matrix over F_r using Gaussian elimination."""
    if not matrix:
        return 0
    
    m = len(matrix)
    n = len(matrix[0])
    mat = [row[:] for row in matrix]
    
    rank = 0
    row = 0
    
    for col in range(n):
        # Find pivot
        pivot = None
        for i in range(row, m):
            if mat[i][col] % r != 0:
                pivot = i
                break
        
        if pivot is None:
            continue
        
        # Swap rows
        mat[row], mat[pivot] = mat[pivot], mat[row]
        
        # Normalize pivot row
        inv = pow(mat[row][col], r - 2, r)
        for j in range(col, n):
            mat[row][j] = (mat[row][j] * inv) % r
        
        # Eliminate other rows
        for i in range(m):
            if i != row and mat[i][col] != 0:
                factor = mat[i][col]
                for j in range(col, n):
                    mat[i][j] = (mat[i][j] - factor * mat[row][j]) % r
        
        rank += 1
        row += 1
        if row == m:
            break
    
    return rank


def random_k_subset(factor_base: List[Tuple[int, int]], k: int, seed: int) -> List[Tuple[int, int]]:
    """Generate a random k-subset of the factor base with given seed."""
    rng = random.Random(seed)
    return rng.sample(factor_base, k)


def compute_z_score(observed: float, control_mean: float, control_sd: float) -> float:
    """Compute z-score."""
    if control_sd == 0:
        return 0.0
    return (observed - control_mean) / control_sd


def stouffer_pool(z_scores: List[float]) -> float:
    """Stouffer's method for pooling z-scores."""
    if not z_scores:
        return 0.0
    return sum(z_scores) / math.sqrt(len(z_scores))


def run_curve_experiment(p: int, seed_base: int = 20261230) -> Dict:
    """Run the complete experiment for a single prime p."""
    print(f"\n=== Processing p = {p} ===")
    
    # Find curve parameters
    b, r = find_curve_params(p)
    print(f"  Curve: y^2 = x^3 + x + {b} (mod {p})")
    print(f"  Order r = {r} (prime: {is_prime(r)}, r != p: {r != p})")
    
    # Alpha = 2.0 => k = floor(sqrt(2*r))
    k = int(math.floor(math.sqrt(2 * r)))
    print(f"  alpha = 2.0, k = floor(sqrt(2*r)) = {k}")
    
    # Build full set of points for the curve (to sample from for controls)
    all_points = []
    for x in range(p):
        pts = get_points_for_x(x, 1, b, p)
        all_points.extend(pts)
    
    print(f"  Total points on curve: {len(all_points)} (expected {r})")
    
    # Build interval factor base: k smallest x-coordinates
    interval_base = build_factor_base_interval(p, 1, b, k)
    print(f"  Interval base size: {len(interval_base)}")
    
    # Find relations for interval base
    interval_relations = find_proper_m3_relations(interval_base, 1, b, p)
    R_interval = len(interval_relations)
    interval_matrix = build_relation_matrix(interval_relations, k)
    rank_interval = rank_f_r(interval_matrix, r)
    print(f"  Interval base: R = {R_interval}, rank_F_r = {rank_interval}")
    
    # Generate C=60 control bases
    C = 60
    seed = seed_base + p
    control_R = []
    control_rank = []
    
    print(f"  Generating {C} control bases with seed {seed}...")
    
    for c in range(C):
        control_seed = seed * 1000 + c
        control_base = random_k_subset(all_points, k, control_seed)
        control_relations = find_proper_m3_relations(control_base, 1, b, p)
        control_R.append(len(control_relations))
        control_matrix = build_relation_matrix(control_relations, k)
        control_rank.append(rank_f_r(control_matrix, r))
        
        if (c + 1) % 10 == 0:
            print(f"    Completed {c + 1}/{C} controls")
    
    # Compute statistics
    mean_R = sum(control_R) / C
    mean_rank = sum(control_rank) / C
    
    # Sample standard deviation
    sd_R = math.sqrt(sum((x - mean_R) ** 2 for x in control_R) / (C - 1)) if C > 1 else 0
    sd_rank = math.sqrt(sum((x - mean_rank) ** 2 for x in control_rank) / (C - 1)) if C > 1 else 0
    
    z_R = compute_z_score(R_interval, mean_R, sd_R)
    z_rank = compute_z_score(rank_interval, mean_rank, sd_rank)
    
    print(f"  Control R: mean={mean_R:.3f}, sd={sd_R:.3f}")
    print(f"  Control rank: mean={mean_rank:.3f}, sd={sd_rank:.3f}")
    print(f"  z_R = {z_R:.3f}, z_rank = {z_rank:.3f}")
    
    # Verify S_3 and kernel for interval base
    s3_violations = 0
    kernel_violations = 0
    
    def verify_relation(base, i, j, k):
        nonlocal s3_violations, kernel_violations
        xi, xj, xk = base[i][0], base[j][0], base[k][0]
        # S_3 check
        # S_3(x1,x2,x3) = (x1-x2)^2*x3^2 - 2*((x1+x2)*(x1*x2+1)+2b)*x3 + (x1*x2-1)^2 - 4b(x1+x2)
        x1, x2, x3 = xi % p, xj % p, xk % p
        term1 = ((x1 - x2) ** 2) % p
        term1 = (term1 * (x3 * x3 % p)) % p
        term2 = (2 * ((x1 + x2) % p) * ((x1 * x2 + 1) % p) + 4 * b) % p
        term2 = (term2 * x3) % p
        term3 = ((x1 * x2 - 1) ** 2 - 4 * b * (x1 + x2)) % p
        s3_val = (term1 - term2 + term3) % p
        if s3_val != 0:
            s3_violations += 1
        
        # Kernel check - verify point sum = 0
        pi, pj, pk = base[i], base[j], base[k]
        found = False
        for si in [1, -1]:
            for sj in [1, -1]:
                for sk in [1, -1]:
                    y_i = pi[1] if si == 1 else (p - pi[1]) % p
                    y_j = pj[1] if sj == 1 else (p - pj[1]) % p
                    y_k = pk[1] if sk == 1 else (p - pk[1]) % p
                    sum1 = point_add(pi[0], y_i, pj[0], y_j, 1, b, p)
                    if sum1 is None:
                        sum2 = None
                    else:
                        sum2 = point_add(sum1[0], sum1[1], pk[0], y_k, 1, b, p)
                    if sum2 is None:
                        found = True
                        break
                if found:
                    break
            if found:
                break
        if not found:
            kernel_violations += 1
    
    for i, j, k_idx in interval_relations:
        verify_relation(interval_base, i, j, k_idx)
    
    # Also check control bases
    for c in range(C):
        control_seed = seed * 1000 + c
        control_base = random_k_subset(all_points, k, control_seed)
        control_relations = find_proper_m3_relations(control_base, 1, b, p)
        for i, j, k_idx in control_relations:
            verify_relation(control_base, i, j, k_idx)
    
    print(f"  S_3 violations: {s3_violations}, Kernel violations: {kernel_violations}")
    
    return {
        'p': p,
        'b': b,
        'r': r,
        'k': k,
        'R_interval': R_interval,
        'rank_interval': rank_interval,
        'control_R': control_R,
        'control_rank': control_rank,
        'mean_R': mean_R,
        'mean_rank': mean_rank,
        'sd_R': sd_R,
        'sd_rank': sd_rank,
        'z_R': z_R,
        'z_rank': z_rank,
        's3_violations': s3_violations,
        'kernel_violations': kernel_violations
    }


def main():
    primes = [35023, 40009, 45007, 50021, 55009, 60013]
    results = []
    
    print("T-10418: Alpha=2.0 interval F_r-rank deficit on larger prime-order curves")
    print("=" * 70)
    
    for p in primes:
        try:
            result = run_curve_experiment(p)
            results.append(result)
        except Exception as e:
            print(f"Error processing p={p}: {e}")
            import traceback
            traceback.print_exc()
            return 1
    
    # Pool results
    print("\n" + "=" * 70)
    print("POOLED RESULTS")
    print("=" * 70)
    
    z_R_scores = [r['z_R'] for r in results]
    z_rank_scores = [r['z_rank'] for r in results]
    
    pooled_Z_R = stouffer_pool(z_R_scores)
    pooled_Z_rank = stouffer_pool(z_rank_scores)
    
    print(f"\nPer-curve summary:")
    for r in results:
        print(f"  p={r['p']:6d}: b={r['b']:3d}, r={r['r']:6d}, k={r['k']:4d}, "
              f"R={r['R_interval']:4d}, rank={r['rank_interval']:4d}, "
              f"z_R={r['z_R']:7.3f}, z_rank={r['z_rank']:7.3f}, "
              f"S3_viol={r['s3_violations']}, ker_viol={r['kernel_violations']}")
    
    print(f"\nPooled Z_R = {pooled_Z_R:.3f}")
    print(f"Pooled Z_rank = {pooled_Z_rank:.3f}")
    
    # Check hypothesis criteria
    curves_with_neg_z_rank = sum(1 for r in results if r['z_rank'] < -1.0)
    hypothesis_supported = (pooled_Z_rank < -2.5) and (curves_with_neg_z_rank >= 3)
    
    print(f"\nHypothesis test:")
    print(f"  Pooled Z_rank < -2.5: {pooled_Z_rank < -2.5} ({pooled_Z_rank:.3f})")
    print(f"  Curves with z_rank < -1.0: {curves_with_neg_z_rank}/6 (need >= 3)")
    print(f"  Hypothesis SUPPORTED: {hypothesis_supported}")
    
    # Verify all curves have prime r and zero violations
    all_prime_r = all(is_prime(r['r']) and r['r'] != r['p'] for r in results)
    zero_s3 = all(r['s3_violations'] == 0 for r in results)
    zero_kernel = all(r['kernel_violations'] == 0 for r in results)
    
    print(f"\nVerification:")
    print(f"  All curves have prime r != p: {all_prime_r}")
    print(f"  Zero S_3 violations: {zero_s3}")
    print(f"  Zero kernel violations: {zero_kernel}")
    
    # Output JSON for verification
    output = {
        'results': results,
        'pooled_Z_R': pooled_Z_R,
        'pooled_Z_rank': pooled_Z_rank,
        'hypothesis_supported': hypothesis_supported,
        'all_prime_r': all_prime_r,
        'zero_s3_violations': zero_s3,
        'zero_kernel_violations': zero_kernel,
        'ok': True
    }
    
    print(f"\n{json.dumps(output)}")
    
    return 0 if hypothesis_supported else 1


if __name__ == "__main__":
    sys.exit(main())