#!/usr/bin/env python3
"""
Solve T-10347: Test whether the Kummer-line degree gap reaches at least 14
on six next small primes p in {163,167,173,179,181,191}.
"""

import sys
import json
import math
import numpy as np
from typing import List, Tuple, Optional, Dict, Any

# ============================================================
# Elliptic curve arithmetic over F_p
# ============================================================

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0:
        return False
    r = int(math.isqrt(n))
    for i in range(3, r + 1, 2):
        if n % i == 0:
            return False
    return True

def tonelli_shanks(n: int, p: int) -> Optional[int]:
    """Find square root of n modulo p (p prime). Returns None if no root."""
    assert 0 <= n < p
    if n == 0:
        return 0
    if p == 2:
        return n
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    # Factor p-1 = Q * 2^S
    Q = p - 1
    S = 0
    while Q % 2 == 0:
        Q //= 2
        S += 1
    # Find a quadratic non-residue z
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    M = S
    c = pow(z, Q, p)
    t = pow(n, Q, p)
    R = pow(n, (Q + 1) // 2, p)
    while t != 1:
        # Find least i, 0 < i < M, such that t^(2^i) = 1
        i = 1
        t2i = (t * t) % p
        while i < M:
            if t2i == 1:
                break
            t2i = (t2i * t2i) % p
            i += 1
        b = pow(c, 1 << (M - i - 1), p)
        M = i
        c = (b * b) % p
        t = (t * c) % p
        R = (R * b) % p
    return R

def count_points(p: int, a: int, b: int) -> int:
    """Count points on y^2 = x^3 + ax + b over F_p (including point at infinity)."""
    count = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            count += 1
        else:
            legendre = pow(rhs, (p - 1) // 2, p)
            if legendre == 1:
                count += 2
    return count

def find_generator(p: int, a: int, b: int, r: int) -> Tuple[int, int]:
    """Find a generator of the prime-order group (order r)."""
    # Try random points until we find one of order r
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            y = 0
            # Check order
            return (x, y)
        legendre = pow(rhs, (p - 1) // 2, p)
        if legendre == 1:
            y = tonelli_shanks(rhs, p)
            if y is not None:
                # Check order by multiplying by r
                pt = scalar_mul(p, a, b, (x, y), r)
                if pt is None:  # point at infinity = order divides r
                    return (x, y)
    raise ValueError("No generator found")

def point_add(p: int, a: int, b: int, P: Optional[Tuple[int, int]], Q: Optional[Tuple[int, int]]) -> Optional[Tuple[int, int]]:
    """Add two points on y^2 = x^3 + ax + b over F_p. None represents point at infinity."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and y1 == y2:
        # Point doubling
        if y1 == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        if x1 == x2:
            return None
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def scalar_mul(p: int, a: int, b: int, P: Tuple[int, int], k: int) -> Optional[Tuple[int, int]]:
    """Multiply point P by scalar k using double-and-add."""
    result = None
    addend = P
    while k > 0:
        if k & 1:
            result = point_add(p, a, b, result, addend)
        addend = point_add(p, a, b, addend, addend)
        k >>= 1
    return result

def get_x_coordinates(p: int, a: int, b: int, P: Tuple[int, int], N: int) -> List[int]:
    """Get x-coordinates of kP for k=1..N."""
    coords = []
    for k in range(1, N + 1):
        pt = scalar_mul(p, a, b, P, k)
        if pt is None:
            coords.append(None)  # point at infinity - shouldn't happen for k=1..N
        else:
            coords.append(pt[0])
    return coords

# ============================================================
# Matrix rank computation over F_p
# ============================================================

def matrix_rank_mod_p(matrix: np.ndarray, p: int) -> int:
    """Compute rank of matrix over F_p using Gaussian elimination."""
    m = matrix.copy() % p
    rows, cols = m.shape
    rank = 0
    row = 0
    for col in range(cols):
        # Find pivot
        pivot = None
        for r in range(row, rows):
            if m[r, col] != 0:
                pivot = r
                break
        if pivot is None:
            continue
        # Swap rows
        if pivot != row:
            m[[row, pivot]] = m[[pivot, row]]
        # Normalize pivot row
        inv = pow(int(m[row, col]), -1, p)
        m[row] = (m[row] * inv) % p
        # Eliminate other rows
        for r in range(rows):
            if r != row and m[r, col] != 0:
                factor = m[r, col]
                m[r] = (m[r] - factor * m[row]) % p
        row += 1
        rank += 1
        if row == rows:
            break
    return rank

def has_null_vector(p: int, a: int, b: int, x_coords: List[int], sigma_n_coords: List[int], d: int) -> bool:
    """Check if the N x 2(d+1) matrix has a nonzero null vector over F_p."""
    N = len(x_coords)
    # Build matrix [x_i^0 .. x_i^d, -sigma_n(x_i)*x_i^0 .. -sigma_n(x_i)*x_i^d]
    matrix = np.zeros((N, 2 * (d + 1)), dtype=np.int64)
    for i in range(N):
        xi = x_coords[i]
        sxi = sigma_n_coords[i]
        for j in range(d + 1):
            matrix[i, j] = pow(xi, j, p)
            matrix[i, d + 1 + j] = (-sxi * pow(xi, j, p)) % p
    rank = matrix_rank_mod_p(matrix, p)
    # Null vector exists iff rank < number of columns
    return rank < 2 * (d + 1)

def find_exact_degree(p: int, a: int, b: int, x_coords: List[int], sigma_n_coords: List[int], N: int) -> int:
    """Find exact minimal d using binary search."""
    # The degree is at most N-1 (trivial bound), but we search up to floor(N/2)
    max_d = N // 2
    lo = 0
    hi = max_d
    # First check if full rank at max_d
    if not has_null_vector(p, a, b, x_coords, sigma_n_coords, max_d):
        return max_d + 1  # Shouldn't happen
    while lo < hi:
        mid = (lo + hi) // 2
        if has_null_vector(p, a, b, x_coords, sigma_n_coords, mid):
            hi = mid
        else:
            lo = mid + 1
    return lo

# ============================================================
# Main task logic
# ============================================================

def find_curves_for_prime(p: int) -> List[Tuple[int, int, int, int, int]]:
    """Find first two curves for prime p. Returns list of (a, b, r, N, generator_x)."""
    curves = []
    sqrt_2p = math.sqrt(2 * p)
    for a in range(1, p):
        for b in range(1, p):
            # Check non-singular
            disc = (4 * a * a * a + 27 * b * b) % p
            if disc == 0:
                continue
            r = count_points(p, a, b)
            if not is_prime(r):
                continue
            if abs(p + 1 - r) >= sqrt_2p:
                continue
            N = (r - 1) // 2
            # Find generator
            try:
                P = find_generator(p, a, b, r)
            except ValueError:
                continue
            curves.append((a, b, r, N, P[0]))
            if len(curves) >= 2:
                return curves
    return curves

def compute_sigma_n_coords(x_coords: List[int], n: int, N: int) -> List[int]:
    """Compute sigma_n(x_i) = x_{n*i mod r} where indices are 1-based for k=1..N.
    
    Since N = (r-1)/2, and we have x-coordinates for k=1..N.
    For n*k, we need to handle:
    - If n*k <= N: sigma_n(x_k) = x_{n*k}
    - If n*k > N: then n*k is in {N+1, ..., r-1}. Since x_{r-k} = x_k,
      we have x_{n*k} = x_{r - n*k} if n*k > N.
    """
    r = 2 * N + 1
    sigma = []
    for k in range(1, N + 1):
        nk = (n * k) % r
        if nk == 0:
            # Point at infinity - shouldn't happen for non-small n
            sigma.append(None)
        elif nk <= N:
            sigma.append(x_coords[nk - 1])
        else:
            # nk > N, so use x_{r - nk} = x_{nk}
            sigma.append(x_coords[r - nk - 1])
    return sigma

def is_non_small(n: int, N: int) -> bool:
    """Check if n is non-small: n^2 > floor((N-1)/2)."""
    return n * n > (N - 1) // 2

def process_curve(p: int, a: int, b: int, r: int, N: int, gen_x: int) -> Dict[str, Any]:
    """Process a single curve, return results for all non-small scalars."""
    print(f"  Processing curve p={p}, a={a}, b={b}, r={r}, N={N}")
    # Find the full generator point
    rhs = (gen_x * gen_x * gen_x + a * gen_x + b) % p
    y = tonelli_shanks(rhs, p)
    if y is None:
        raise ValueError(f"No y-coordinate for generator x={gen_x}")
    P = (gen_x, y)
    
    # Get x-coordinates
    x_coords = get_x_coordinates(p, a, b, P, N)
    
    # Check for None (point at infinity)
    if any(x is None for x in x_coords):
        raise ValueError("Point at infinity encountered in k=1..N")
    
    results = []
    non_small_count = 0
    
    for n in range(1, N + 1):
        if not is_non_small(n, N):
            continue
        non_small_count += 1
        sigma_n_coords = compute_sigma_n_coords(x_coords, n, N)
        if any(s is None for s in sigma_n_coords):
            continue
        d = find_exact_degree(p, a, b, x_coords, sigma_n_coords, N)
        gap = (N // 2) - d
        results.append({
            'n': n,
            'degree': d,
            'floor_N2': N // 2,
            'gap': gap
        })
    
    print(f"    Processed {non_small_count} non-small scalars")
    return {
        'p': p,
        'a': a,
        'b': b,
        'r': r,
        'N': N,
        'results': results
    }

def validate_anchors():
    """Validate the pipeline against known anchors."""
    print("Validating anchors...")
    
    # Anchor 1: p=151, a=1, b=4, n=54, d=27 (gap 13)
    p, a, b = 151, 1, 4
    r = count_points(p, a, b)
    N = (r - 1) // 2
    P = find_generator(p, a, b, r)
    x_coords = get_x_coordinates(p, a, b, P, N)
    n = 54
    sigma_n = compute_sigma_n_coords(x_coords, n, N)
    d = find_exact_degree(p, a, b, x_coords, sigma_n, N)
    expected_d = 27
    assert d == expected_d, f"Anchor 1 failed: got d={d}, expected {expected_d}"
    print(f"  Anchor 1 (p=151,a=1,b=4,n=54): d={d} ✓")
    
    # Anchor 2: p=149, a=1, b=15, n=50, d<=25 (gap >=12)
    p, a, b = 149, 1, 15
    r = count_points(p, a, b)
    N = (r - 1) // 2
    P = find_generator(p, a, b, r)
    x_coords = get_x_coordinates(p, a, b, P, N)
    n = 50
    sigma_n = compute_sigma_n_coords(x_coords, n, N)
    d = find_exact_degree(p, a, b, x_coords, sigma_n, N)
    assert d <= 25, f"Anchor 2 failed: got d={d}, expected <=25"
    print(f"  Anchor 2 (p=149,a=1,b=15,n=50): d={d} ✓")
    
    # Anchor 3: p=101, a=1, b=32, n=40, d<=22 (gap >=2)
    p, a, b = 101, 1, 32
    r = count_points(p, a, b)
    N = (r - 1) // 2
    P = find_generator(p, a, b, r)
    x_coords = get_x_coordinates(p, a, b, P, N)
    n = 40
    sigma_n = compute_sigma_n_coords(x_coords, n, N)
    d = find_exact_degree(p, a, b, x_coords, sigma_n, N)
    assert d <= 22, f"Anchor 3 failed: got d={d}, expected <=22"
    print(f"  Anchor 3 (p=101,a=1,b=32,n=40): d={d} ✓")
    
    print("All anchors validated!")

def main():
    primes = [163, 167, 173, 179, 181, 191]
    
    # Validate anchors first
    validate_anchors()
    
    all_curves = []
    
    for p in primes:
        print(f"\nFinding curves for p={p}...")
        curves = find_curves_for_prime(p)
        if len(curves) < 2:
            print(f"WARNING: Only found {len(curves)} curves for p={p}")
        for a, b, r, N, gen_x in curves:
            print(f"  Found: a={a}, b={b}, r={r}, N={N}")
            all_curves.append((p, a, b, r, N, gen_x))
    
    if len(all_curves) != 12:
        print(f"ERROR: Expected 12 curves, got {len(all_curves)}")
        sys.exit(1)
    
    print(f"\nTotal curves found: {len(all_curves)}")
    
    # Process each curve
    all_results = []
    gap14_results = []
    
    for p, a, b, r, N, gen_x in all_curves:
        result = process_curve(p, a, b, r, N, gen_x)
        all_results.append(result)
        
        # Check for gap >= 14
        for item in result['results']:
            if item['gap'] >= 14:
                gap14_results.append({
                    'p': p,
                    'a': a,
                    'b': b,
                    'r': r,
                    'N': N,
                    'n': item['n'],
                    'degree': item['degree'],
                    'floor_N2': item['floor_N2'],
                    'gap': item['gap']
                })
    
    # Print summary
    print("\n" + "="*60)
    print("SUMMARY")
    print("="*60)
    
    for result in all_results:
        p, a, b, r, N = result['p'], result['a'], result['b'], result['r'], result['N']
        print(f"\np={p}, a={a}, b={b}, r={r}, N={N}")
        for item in result['results']:
            if item['gap'] >= 10:  # Show gaps >= 10
                print(f"  n={item['n']}: d={item['degree']}, floor(N/2)={item['floor_N2']}, gap={item['gap']}")
    
    print(f"\n\nGap >= 14 results: {len(gap14_results)}")
    for item in gap14_results:
        print(f"  p={item['p']}, a={item['a']}, b={item['b']}, r={item['r']}, N={item['N']}, n={item['n']}, d={item['degree']}, gap={item['gap']}")
    
    # Prepare machine-readable summary
    summary = {
        'task': 'T-10347',
        'hypothesis': 'At least one non-small scalar has exact minimal linear-system degree <= floor(N/2)-14',
        'primes_tested': primes,
        'curves': [
            {
                'p': r['p'],
                'a': r['a'],
                'b': r['b'],
                'r': r['r'],
                'N': r['N'],
                'non_small_scalars_tested': len(r['results']),
                'gap14_scalars': [
                    {'n': item['n'], 'degree': item['degree'], 'gap': item['gap']}
                    for item in r['results'] if item['gap'] >= 14
                ]
            }
            for r in all_results
        ],
        'gap14_count': len(gap14_results),
        'gap14_details': gap14_results,
        'outcome': 'supports' if gap14_results else 'refutes'
    }
    
    # Write summary to file
    with open('summary.json', 'w') as f:
        json.dump(summary, f, indent=2)
    
    print("\n" + "="*60)
    print(f"OUTCOME: {summary['outcome'].upper()}")
    print("="*60)
    
    return summary

if __name__ == '__main__':
    main()