#!/usr/bin/env python3
"""
T-10490: Legendre-symbol spectrum and division-polynomial sign pseudorandomness
of x(P) - x(nP) on prime-order E(F_p)

Pure-Python exact enumeration verification script.
"""

import math
import sys
import json
import time
from typing import List, Tuple, Dict, Optional

# ============================================================
# Elliptic curve arithmetic over F_p
# ============================================================

def legendre_symbol(a: int, p: int) -> int:
    """Compute Legendre symbol (a/p) for prime p. Returns -1, 0, or 1."""
    a = a % p
    if a == 0:
        return 0
    # Euler's criterion
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def is_prime(n: int) -> bool:
    """Deterministic Miller-Rabin for n < 2^64."""
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    # Bases sufficient for n < 2^64
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def tonelli_shanks(n: int, p: int) -> Optional[int]:
    """Find square root of n modulo p (p prime). Returns None if no root."""
    n = n % p
    if n == 0:
        return 0
    if p == 2:
        return n
    if legendre_symbol(n, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    # Factor p-1 = q * 2^s
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    # Find a quadratic non-residue
    z = 2
    while legendre_symbol(z, p) != -1:
        z += 1
    c = pow(z, q, p)
    r = pow(n, (q + 1) // 2, p)
    t = pow(n, q, p)
    m = s
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
            if i == m:
                return None
        b = pow(c, 1 << (m - i - 1), p)
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i
    return r


def count_points(p: int, a: int, b: int) -> int:
    """Count points on y^2 = x^3 + ax + b over F_p using Legendre sum."""
    count = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        ls = legendre_symbol(rhs, p)
        if ls == 0:
            count += 1
        elif ls == 1:
            count += 2
    return count


def find_generator(p: int, a: int, b: int, r: int) -> Tuple[int, int]:
    """Find a generator of E(F_p) of prime order r."""
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            # y = 0, point of order 2 (but r is prime odd, so this can't be generator)
            continue
        if legendre_symbol(rhs, p) == 1:
            y = tonelli_shanks(rhs, p)
            # Check if this point has order r
            px, py = x, y
            for _ in range(r - 1):
                # Double-and-add to compute r*P
                # We just need to check r*P = O
                pass
            # Actually, let's use scalar multiplication
            # Since r is prime, any non-identity point is a generator
            return x, y
    raise ValueError("No generator found")


def point_add(p: int, a: int, b: int, P: Optional[Tuple[int, int]], Q: Optional[Tuple[int, int]]) -> Optional[Tuple[int, int]]:
    """Add two points on y^2 = x^3 + ax + b over F_p. None represents O."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if x1 == x2 and y1 == y2:
        # Point doubling
        if y1 == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return x3, y3


def scalar_mult(p: int, a: int, b: int, k: int, P: Tuple[int, int]) -> Optional[Tuple[int, int]]:
    """Compute k*P on elliptic curve."""
    result = None
    addend = P
    while k > 0:
        if k & 1:
            result = point_add(p, a, b, result, addend)
        addend = point_add(p, a, b, addend, addend)
        k >>= 1
    return result


def x_double(p: int, a: int, b: int, x: int) -> int:
    """Compute x-coordinate of 2P given x-coordinate of P, using division polynomial formula.
    
    x(2P) = (x^4 - 2ax^2 - 8bx + a^2) / (4(x^3 + ax + b))
    """
    # Compute numerator and denominator modulo p
    x2 = (x * x) % p
    x4 = (x2 * x2) % p
    num = (x4 - 2 * a * x2 - 8 * b * x + a * a) % p
    den = (4 * (x * x2 + a * x + b)) % p
    if den == 0:
        raise ValueError("Denominator zero in doubling")
    return (num * pow(den, -1, p)) % p


def x_mult(p: int, a: int, b: int, x: int, n: int) -> int:
    """Compute x-coordinate of nP given x-coordinate of P, using division polynomials.
    
    This is more efficient than full point multiplication.
    We use the recurrence: x(nP) = (phi_n(x) / psi_n(x)^2) where
    psi_n are division polynomials.
    """
    # For this task, we'll use the Kummer line approach with full orbit
    # Actually, let's precompute the entire orbit and use index mapping
    pass


def build_kummer_orbit(p: int, a: int, b: int, G: Tuple[int, int], r: int) -> List[int]:
    """Build the Kummer line X(E) = {x(kG) : k=1..N} where N=(r-1)/2.
    
    Returns list of x-coordinates for k=1..N (distinct x-coordinates).
    Since x(kG) = x(-kG) = x((r-k)G), the orbit for k=1..N gives all distinct x.
    """
    N = (r - 1) // 2
    orbit = []
    current = G
    for k in range(1, N + 1):
        orbit.append(current[0])
        current = point_add(p, a, b, current, G)
    return orbit


def build_x_n_map(orbit: List[int], r: int) -> Dict[int, Dict[int, int]]:
    """Build x_n maps: for each n, map index k (1-based) to index of x(n*k*G).
    
    Since x(kG) = x((r-k)G), we map k*n mod r to the appropriate index in 1..N.
    """
    N = len(orbit)
    # Build inverse map from x-coordinate to index (1-based)
    x_to_idx = {x: i+1 for i, x in enumerate(orbit)}
    
    x_n_maps = {}
    for n in range(2, N + 1):
        mapping = {}
        for k in range(1, N + 1):
            kn = (k * n) % r
            if kn == 0:
                # This shouldn't happen since n,k < r and r is prime
                continue
            # Map to 1..N using symmetry x(kn) = x(r-kn)
            if kn > N:
                kn = r - kn
            mapping[k] = kn
        x_n_maps[n] = mapping
    return x_n_maps


def compute_legendre_table(p: int) -> List[int]:
    """Precompute Legendre symbols for all values 0..p-1."""
    table = [0] * p
    for a in range(1, p):
        table[a] = 1 if pow(a, (p - 1) // 2, p) == 1 else -1
    return table


def find_curves() -> List[Dict]:
    """Find the 8 deterministic prime-order curves."""
    primes = [503, 601, 701, 809, 907, 1009, 1201, 1511]
    a = 1
    curves = []
    
    for p in primes:
        found = False
        for b in range(1, p):
            # Check non-singular
            if (4 * a * a * a + 27 * b * b) % p == 0:
                continue
            r = count_points(p, a, b)
            if r != p and is_prime(r):
                # Found curve
                G = find_generator(p, a, b, r)
                curves.append({
                    'p': p, 'a': a, 'b': b, 'r': r, 'N': (r - 1) // 2,
                    'G': G
                })
                found = True
                break
        if not found:
            raise ValueError(f"No curve found for p={p}")
    return curves


def verify_curve(curve: Dict, legendre_table: List[int]) -> Dict:
    """Perform all verifications and computations for a single curve."""
    p = curve['p']
    a = curve['a']
    b = curve['b']
    r = curve['r']
    N = curve['N']
    G = curve['G']
    
    print(f"  p={p}, a={a}, b={b}, r={r}, N={N}")
    
    # Build Kummer orbit
    orbit = build_kummer_orbit(p, a, b, G, r)
    assert len(orbit) == N
    
    # Build x_n maps
    x_n_maps = build_x_n_map(orbit, r)
    
    # Verify x - x_n(x) != 0 and compute S(n)
    S = {}
    max_abs_Z = 0.0
    sum_Z = 0.0
    sum_Z2 = 0.0
    sqrt_N = math.sqrt(N)
    
    # Check x - x_n(x) != 0 for all n, all x
    zero_violations = 0
    
    for n in range(2, N + 1):
        mapping = x_n_maps[n]
        s_n = 0
        for k in range(1, N + 1):
            x_k = orbit[k - 1]
            x_kn = orbit[mapping[k] - 1]
            diff = (x_k - x_kn) % p
            if diff == 0:
                zero_violations += 1
            s_n += legendre_table[diff]
        S[n] = s_n
        Z_n = s_n / sqrt_N
        sum_Z += Z_n
        sum_Z2 += Z_n * Z_n
        if abs(Z_n) > max_abs_Z:
            max_abs_Z = abs(Z_n)
    
    mean_Z = sum_Z / (N - 1)
    M2 = sum_Z2 / (N - 1)
    
    # Verify inverse-scalar reciprocity
    # n^{-1} satisfies n * n^{-1} ≡ ±1 (mod r)
    # Since we're mapping to 1..N, we need to find the representative in 2..N
    legendre_minus_1 = legendre_table[p - 1]  # (-1/p)
    
    reciprocity_violations = 0
    for n in range(2, N + 1):
        # Find n_inv such that n * n_inv ≡ ±1 (mod r)
        # Compute modular inverse of n mod r
        n_inv_mod = pow(n, -1, r)
        # Check both n_inv and r - n_inv (which is -n_inv)
        cand1 = n_inv_mod
        cand2 = r - n_inv_mod
        # Map to 1..N
        if cand1 > N:
            cand1 = r - cand1
        if cand2 > N:
            cand2 = r - cand2
        # Should be in 2..N (since n >= 2, n_inv != 1)
        n_inv = cand1 if cand1 >= 2 else cand2
        if n_inv < 2 or n_inv > N:
            # This shouldn't happen for prime r > 5
            continue
        
        expected = legendre_minus_1 * S[n]
        if S[n_inv] != expected:
            reciprocity_violations += 1
    
    # Verify n=2 division polynomial identity
    # (x - x(2P)/p) = (3x^4 + 6ax^2 + 12bx - a^2 / p) for all affine P
    # We need to check over all r-1 affine points
    divpoly2_violations = 0
    
    # Iterate over all x in F_p, find corresponding y
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            y = 0
            # Single point (x, 0)
            x2P = x_double(p, a, b, x)
            lhs = legendre_table[(x - x2P) % p]
            # Division polynomial formula for n=2
            # psi_2 = 2y, but we use the x-coordinate formula
            # 3x^4 + 6ax^2 + 12bx - a^2
            x2 = (x * x) % p
            x4 = (x2 * x2) % p
            poly = (3 * x4 + 6 * a * x2 + 12 * b * x - a * a) % p
            rhs_val = legendre_table[poly]
            if lhs != rhs_val:
                divpoly2_violations += 1
        elif legendre_table[rhs] == 1:
            # Two points with this x
            x2P = x_double(p, a, b, x)
            lhs = legendre_table[(x - x2P) % p]
            x2 = (x * x) % p
            x4 = (x2 * x2) % p
            poly = (3 * x4 + 6 * a * x2 + 12 * b * x - a * a) % p
            rhs_val = legendre_table[poly]
            if lhs != rhs_val:
                divpoly2_violations += 2  # both points
    
    # Small scalars Z(n)^2 for n=2,3,4,5
    small_scalar_Z2 = []
    for n in [2, 3, 4, 5]:
        if n <= N:
            Z_n = S[n] / sqrt_N
            small_scalar_Z2.append(Z_n * Z_n)
    
    return {
        'p': p, 'a': a, 'b': b, 'r': r, 'N': N,
        'mean_Z': mean_Z,
        'M2': M2,
        'max_abs_Z': max_abs_Z,
        'zero_violations': zero_violations,
        'reciprocity_violations': reciprocity_violations,
        'divpoly2_violations': divpoly2_violations,
        'small_scalar_Z2': small_scalar_Z2,
        'S': S,
    }


def main():
    start_time = time.time()
    
    print("Finding 8 deterministic prime-order curves...")
    curves = find_curves()
    print(f"Found {len(curves)} curves")
    
    all_results = []
    all_small_scalar_Z2 = []
    
    for curve in curves:
        p = curve['p']
        print(f"\nProcessing curve p={p}...")
        
        # Precompute Legendre table
        legendre_table = compute_legendre_table(p)
        
        result = verify_curve(curve, legendre_table)
        all_results.append(result)
        all_small_scalar_Z2.extend(result['small_scalar_Z2'])
        
        print(f"  mean_Z = {result['mean_Z']:.6f}")
        print(f"  M2 = {result['M2']:.6f}")
        print(f"  max|Z| = {result['max_abs_Z']:.6f}")
        print(f"  zero_violations = {result['zero_violations']}")
        print(f"  reciprocity_violations = {result['reciprocity_violations']}")
        print(f"  divpoly2_violations = {result['divpoly2_violations']}")
        print(f"  small_scalar_Z2 = {[f'{v:.6f}' for v in result['small_scalar_Z2']]}")
    
    # Pooled small-scalar statistics
    pooled_mean_Z2 = sum(all_small_scalar_Z2) / len(all_small_scalar_Z2) if all_small_scalar_Z2 else 0
    print(f"\nPooled small-scalar mean Z^2 = {pooled_mean_Z2:.6f} (n={len(all_small_scalar_Z2)})")
    
    # Check quantitative clauses
    clause1 = all(abs(r['mean_Z']) <= 0.25 for r in all_results)
    clause2a = all(0.75 <= r['M2'] <= 1.25 for r in all_results)
    clause2b = all(r['max_abs_Z'] <= 4.5 for r in all_results)
    clause3 = 0.50 <= pooled_mean_Z2 <= 1.80
    
    # Check exact identities
    exact_identities_ok = all(
        r['zero_violations'] == 0 and 
        r['reciprocity_violations'] == 0 and 
        r['divpoly2_violations'] == 0
        for r in all_results
    )
    
    print("\n" + "="*60)
    print("VERIFICATION RESULTS")
    print("="*60)
    print(f"Exact identities (0 violations): {'PASS' if exact_identities_ok else 'FAIL'}")
    print(f"  Zero violations: {all(r['zero_violations'] == 0 for r in all_results)}")
    print(f"  Reciprocity: {all(r['reciprocity_violations'] == 0 for r in all_results)}")
    print(f"  n=2 divpoly: {all(r['divpoly2_violations'] == 0 for r in all_results)}")
    print(f"Clause 1 (|mean Z| ≤ 0.25): {'PASS' if clause1 else 'FAIL'}")
    print(f"Clause 2a (M2 ∈ [0.75, 1.25]): {'PASS' if clause2a else 'FAIL'}")
    print(f"Clause 2b (max|Z| ≤ 4.5): {'PASS' if clause2b else 'FAIL'}")
    print(f"Clause 3 (pooled Z^2 ∈ [0.50, 1.80]): {'PASS' if clause3 else 'FAIL'}")
    
    overall = exact_identities_ok and clause1 and clause2a and clause2b and clause3
    print(f"\nOVERALL: {'SUPPORTED' if overall else 'REFUTED'}")
    
    elapsed = time.time() - start_time
    print(f"Elapsed time: {elapsed:.2f} seconds")
    
    # Prepare output for ecdlp check
    output = {
        'curves': [
            {
                'p': r['p'], 'a': r['a'], 'b': r['b'], 'r': r['r'], 'N': r['N'],
                'mean_Z': r['mean_Z'],
                'M2': r['M2'],
                'max_abs_Z': r['max_abs_Z'],
                'zero_violations': r['zero_violations'],
                'reciprocity_violations': r['reciprocity_violations'],
                'divpoly2_violations': r['divpoly2_violations'],
                'small_scalar_Z2': r['small_scalar_Z2'],
            }
            for r in all_results
        ],
        'pooled_small_scalar_mean_Z2': pooled_mean_Z2,
        'clauses': {
            'exact_identities': exact_identities_ok,
            'clause1_mean_Z': clause1,
            'clause2a_M2': clause2a,
            'clause2b_max_Z': clause2b,
            'clause3_pooled': clause3,
        },
        'overall': overall,
        'elapsed_seconds': elapsed,
    }
    
    with open('t10490_results.json', 'w') as f:
        json.dump(output, f, indent=2)
    
    # Also write a simple REPORT.md
    with open('REPORT.md', 'w') as f:
        f.write("# T-10490 Verification Report\n\n")
        f.write(f"**Overall verdict:** {'SUPPORTED' if overall else 'REFUTED'}\n\n")
        f.write(f"**Elapsed time:** {elapsed:.2f} seconds\n\n")
        f.write("## Per-curve results\n\n")
        f.write("| p | r | N | mean Z | M2 | max|Z| | zero viol. | recip. viol. | divpoly2 viol. |\n")
        f.write("|---|---|---|--------|-----|--------|------------|--------------|----------------|\n")
        for r in all_results:
            f.write(f"| {r['p']} | {r['r']} | {r['N']} | {r['mean_Z']:.6f} | {r['M2']:.6f} | {r['max_abs_Z']:.6f} | {r['zero_violations']} | {r['reciprocity_violations']} | {r['divpoly2_violations']} |\n")
        f.write(f"\n## Pooled small-scalar mean Z^2: {pooled_mean_Z2:.6f} (32 values)\n\n")
        f.write("## Clause checks\n\n")
        f.write(f"- Exact identities (0 violations): {'PASS' if exact_identities_ok else 'FAIL'}\n")
        f.write(f"- Clause 1 (|mean Z| ≤ 0.25): {'PASS' if clause1 else 'FAIL'}\n")
        f.write(f"- Clause 2a (M2 ∈ [0.75, 1.25]): {'PASS' if clause2a else 'FAIL'}\n")
        f.write(f"- Clause 2b (max|Z| ≤ 4.5): {'PASS' if clause2b else 'FAIL'}\n")
        f.write(f"- Clause 3 (pooled Z^2 ∈ [0.50, 1.80]): {'PASS' if clause3 else 'FAIL'}\n")
    
    # Output JSON for verification
    print(json.dumps({"ok": overall}))
    return 0 if overall else 1


if __name__ == '__main__':
    sys.exit(main())