#!/usr/bin/env python3
"""
Verification script for T-10354: Higher-order p-adic r-torsion lift digits and scalar-correlation barrier in Z/p^3Z.

Tests 12 deterministic non-anomalous prime-order curves E/F_p: y^2 = x^3 + x + b
for p in {251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313}.

Verifies:
1. Exact Z/p^3Z torsion splitting and lift-independence
2. Negation invariance x_k(-P) = x_k(P) for k=1,2
3. 5-bin Pearson chi-square uniformity of x_2 (p-value > 0.01)
4. Pearson correlations with max |rho|*sqrt(N) <= 3.5 per curve, pooled Stouffer |Z| <= 2.5
"""

import sys
import math
from typing import List, Tuple, Dict, Any
from dataclasses import dataclass

# =============================================================================
# Finite Field Arithmetic
# =============================================================================

def mod_inv(a: int, m: int) -> int:
    """Modular inverse using extended Euclidean algorithm."""
    a = a % m
    if a == 0:
        raise ValueError("No inverse for 0")
    def egcd(a, b):
        if b == 0:
            return (a, 1, 0)
        g, x1, y1 = egcd(b, a % b)
        return (g, y1, x1 - (a // b) * y1)
    g, x, _ = egcd(a, m)
    if g != 1:
        raise ValueError(f"No inverse: gcd({a}, {m}) = {g}")
    return x % m

# =============================================================================
# Elliptic Curve Point Counting over F_p (Brute Force for small p)
# =============================================================================

def legendre_symbol(a: int, p: int) -> int:
    """Compute Legendre symbol (a|p) for odd prime p."""
    a = a % p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1

def count_points_fp(p: int, a: int, b: int) -> int:
    """Count points on y^2 = x^3 + a*x + b over F_p (including point at infinity)."""
    count = 1  # Point at infinity
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        ls = legendre_symbol(rhs, p)
        if ls == 0:
            count += 1  # y = 0
        elif ls == 1:
            count += 2  # y and -y
    return count

def is_prime(n: int) -> bool:
    """Simple primality test for numbers up to ~10^6."""
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    i = 5
    while i * i <= n:
        if n % i == 0 or n % (i + 2) == 0:
            return False
        i += 6
    return True

def find_curve_params(primes: List[int]) -> List[Tuple[int, int, int]]:
    """Find smallest b >= 1 for each p giving non-singular prime-order curve with r != p."""
    curves = []
    for p in primes:
        for b in range(1, p):
            # Check non-singular: 4*a^3 + 27*b^2 != 0 (mod p), here a=1 so 4 + 27*b^2 != 0
            disc = (4 + 27 * b * b) % p
            if disc == 0:
                continue
            r = count_points_fp(p, 1, b)
            if is_prime(r) and r != p:
                curves.append((p, b, r))
                break
        else:
            raise ValueError(f"No suitable curve found for p={p}")
    return curves

# =============================================================================
# Elliptic Curve Arithmetic over Z/mZ using Jacobian Coordinates
# =============================================================================

@dataclass(frozen=True)
class JPoint:
    """Elliptic curve point in Jacobian coordinates (X:Y:Z) where x=X/Z^2, y=Y/Z^3."""
    X: int
    Y: int
    Z: int
    
    @staticmethod
    def inf() -> 'JPoint':
        return JPoint(1, 1, 0)
    
    @staticmethod
    def from_affine(x: int, y: int, modulus: int) -> 'JPoint':
        return JPoint(x % modulus, y % modulus, 1)
    
    def is_infinity(self) -> bool:
        return self.Z == 0
    
    def to_affine(self, modulus: int) -> Tuple[int, int]:
        if self.is_infinity():
            raise ValueError("Point at infinity has no affine coordinates")
        # x = X/Z^2, y = Y/Z^3
        Z_inv = mod_inv(self.Z, modulus)
        Z2_inv = (Z_inv * Z_inv) % modulus
        Z3_inv = (Z2_inv * Z_inv) % modulus
        x = (self.X * Z2_inv) % modulus
        y = (self.Y * Z3_inv) % modulus
        return (x, y)

def jac_double(P: JPoint, a: int, modulus: int) -> JPoint:
    """Double a point in Jacobian coordinates: y^2 = x^3 + a*x + b."""
    if P.is_infinity():
        return JPoint.inf()
    
    X1, Y1, Z1 = P.X, P.Y, P.Z
    
    # Standard Jacobian doubling formulas for y^2 = x^3 + a*x + b
    A = (X1 * X1) % modulus
    B = (Y1 * Y1) % modulus
    C = (B * B) % modulus
    X1_B = (X1 + B) % modulus
    D = (2 * ((X1_B * X1_B - A - C) % modulus)) % modulus
    Z1_sq = (Z1 * Z1) % modulus
    Z1_4 = (Z1_sq * Z1_sq) % modulus
    E = (3 * A + a * Z1_4) % modulus
    F = (E * E) % modulus
    X3 = (F - 2 * D) % modulus
    Y3 = (E * ((D - X3) % modulus) - 8 * C) % modulus
    Z3 = (2 * Y1 * Z1) % modulus
    
    return JPoint(X3, Y3, Z3)

def jac_add(P: JPoint, Q: JPoint, a: int, modulus: int) -> JPoint:
    """Add two points in Jacobian coordinates."""
    if P.is_infinity():
        return Q
    if Q.is_infinity():
        return P
    
    X1, Y1, Z1 = P.X, P.Y, P.Z
    X2, Y2, Z2 = Q.X, Q.Y, Q.Z
    
    Z1_sq = (Z1 * Z1) % modulus
    Z2_sq = (Z2 * Z2) % modulus
    U1 = (X1 * Z2_sq) % modulus
    U2 = (X2 * Z1_sq) % modulus
    
    Z1_cu = (Z1_sq * Z1) % modulus
    Z2_cu = (Z2_sq * Z2) % modulus
    S1 = (Y1 * Z2_cu) % modulus
    S2 = (Y2 * Z1_cu) % modulus
    
    if U1 == U2:
        if S1 == S2:
            return jac_double(P, a, modulus)
        else:
            return JPoint.inf()
    
    H = (U2 - U1) % modulus
    R = (S2 - S1) % modulus
    H_sq = (H * H) % modulus
    H_cu = (H_sq * H) % modulus
    U1_H_sq = (U1 * H_sq) % modulus
    
    X3 = (R * R - H_cu - 2 * U1_H_sq) % modulus
    Y3 = (R * (U1_H_sq - X3) - S1 * H_cu) % modulus
    Z3 = (H * Z1 * Z2) % modulus
    
    return JPoint(X3, Y3, Z3)

def jac_neg(P: JPoint, modulus: int) -> JPoint:
    """Negate a point: -(X:Y:Z) = (X:-Y:Z)."""
    if P.is_infinity():
        return JPoint.inf()
    return JPoint(P.X, (-P.Y) % modulus, P.Z)

def jac_scalar_mul(k: int, P: JPoint, a: int, modulus: int) -> JPoint:
    """Scalar multiplication k*P using double-and-add in Jacobian coordinates."""
    if k == 0 or P.is_infinity():
        return JPoint.inf()
    if k < 0:
        return jac_scalar_mul(-k, jac_neg(P, modulus), a, modulus)
    
    result = JPoint.inf()
    addend = P
    while k > 0:
        if k & 1:
            result = jac_add(result, addend, a, modulus)
        addend = jac_double(addend, a, modulus)
        k >>= 1
    return result

# =============================================================================
# Hensel Lifting from F_p to Z/p^3Z
# =============================================================================

def hensel_lift_point(x0: int, y0: int, a: int, b: int, p: int, target_prec: int = 3) -> List[Tuple[int, int]]:
    """Lift a specific point (x0, y0) from F_p to Z/p^target_prec Z."""
    results = [(x0, y0)]
    for k in range(1, target_prec):
        pk = p ** k
        pk1 = p ** (k + 1)
        new_results = []
        for x, y in results:
            lhs = (y * y) % pk1
            rhs = (x * x * x + a * x + b) % pk1
            C = ((lhs - rhs) // pk) % p
            
            two_y = (2 * y) % p
            deriv = (3 * x * x + a) % p
            
            if two_y != 0:
                two_y_inv = mod_inv(two_y, p)
                for dx in range(p):
                    dy = (two_y_inv * ((deriv * dx - C) % p)) % p
                    new_x = (x + pk * dx) % pk1
                    new_y = (y + pk * dy) % pk1
                    new_results.append((new_x, new_y))
            else:
                if deriv != 0:
                    dx = (mod_inv(deriv, p) * C) % p
                    for dy in range(p):
                        new_x = (x + pk * dx) % pk1
                        new_y = (y + pk * dy) % pk1
                        new_results.append((new_x, new_y))
                else:
                    if C == 0:
                        for dx in range(p):
                            for dy in range(p):
                                new_x = (x + pk * dx) % pk1
                                new_y = (y + pk * dy) % pk1
                                new_results.append((new_x, new_y))
        results = new_results
    return results

# =============================================================================
# Find Generator G with minimal x, then minimal y
# =============================================================================

def find_generator(p: int, a: int, b: int, r: int) -> Tuple[int, int]:
    """Find generator G = (x_G, y_G) with minimal x_G, then minimal y_G."""
    points = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        for y in range(p):
            if (y * y) % p == rhs:
                points.append((x, y))
    
    for x, y in sorted(points):
        P = JPoint.from_affine(x, y, p)
        rP = jac_scalar_mul(r, P, a, p)
        if rP.is_infinity() and not P.is_infinity():
            return (x, y)
    raise ValueError("No generator found")

# =============================================================================
# Compute r-torsion lift in Z/p^3Z
# =============================================================================

def compute_r_torsion_lift(x_lift: int, y_lift: int, a: int, b: int, p: int, r: int, p3: int) -> Tuple[int, int]:
    """
    Given a Hensel lift (x_lift, y_lift) in Z/p^3Z, compute the unique r-torsion lift.
    
    Formula: P_r = [u]([p^2]P_lift) where u ≡ (p^2)^{-1} (mod r)
    """
    p2 = p * p
    u = mod_inv(p2 % r, r)
    
    P_lift = JPoint.from_affine(x_lift, y_lift, p3)
    p2_P = jac_scalar_mul(p2, P_lift, a, p3)
    P_r = jac_scalar_mul(u, p2_P, a, p3)
    
    return P_r.to_affine(p3)

def extract_padic_digits(x: int, p: int) -> Tuple[int, int, int]:
    """Extract x_0, x_1, x_2 from x = x_0 + p*x_1 + p^2*x_2 (mod p^3)."""
    x0 = x % p
    x1 = (x // p) % p
    x2 = (x // (p * p)) % p
    return (x0, x1, x2)

# =============================================================================
# Statistical Tests
# =============================================================================

def pearson_chi2_uniformity(values: List[int], p: int, num_bins: int = 5) -> Tuple[float, float]:
    """Compute Pearson chi-square test for uniformity over num_bins equal-width bins."""
    N = len(values)
    expected = N / num_bins
    bin_width = (p + num_bins - 1) // num_bins
    
    counts = [0] * num_bins
    for v in values:
        bin_idx = min(v // bin_width, num_bins - 1)
        counts[bin_idx] += 1
    
    chi2 = sum((c - expected) ** 2 / expected for c in counts)
    df = num_bins - 1
    p_value = chi2_sf(chi2, df)
    return chi2, p_value

def chi2_sf(x: float, df: int) -> float:
    """Survival function (1 - CDF) of chi-square distribution."""
    if df == 4:
        return (1 + x / 2) * math.exp(-x / 2)
    elif df == 2:
        return math.exp(-x / 2)
    elif df == 1:
        return 2 * (1 - normal_cdf(math.sqrt(x)))
    else:
        h = 2 / (9 * df)
        z = (math.pow(x / df, 1/3) - 1 + h) / math.sqrt(h)
        return 1 - normal_cdf(z)

def normal_cdf(x: float) -> float:
    """Standard normal CDF approximation (Abramowitz and Stegun)."""
    t = 1 / (1 + 0.2316419 * abs(x))
    poly = ((((1.330274429 * t - 1.821255978) * t + 1.781477937) * t - 0.356563782) * t + 0.319381530) * t
    cdf = 1 - poly * math.exp(-x * x / 2) / math.sqrt(2 * math.pi)
    return cdf if x >= 0 else 1 - cdf

def normal_ppf(p: float) -> float:
    """Standard normal percent point function (inverse CDF)."""
    if p <= 0 or p >= 1:
        return float('inf') if p >= 1 else float('-inf')
    if p > 0.5:
        return -normal_ppf(1 - p)
    t = math.sqrt(-2 * math.log(p))
    c0, c1, c2 = 2.515517, 0.802853, 0.010328
    d1, d2, d3 = 1.432788, 0.189269, 0.001308
    num = c0 + t * (c1 + t * c2)
    den = 1 + t * (d1 + t * (d2 + t * d3))
    return -(t - num / den)

def pearson_correlation(x: List[float], y: List[float]) -> float:
    """Compute Pearson correlation coefficient."""
    n = len(x)
    if n != len(y) or n < 2:
        return 0.0
    mx = sum(x) / n
    my = sum(y) / n
    cov = sum((xi - mx) * (yi - my) for xi, yi in zip(x, y))
    var_x = sum((xi - mx) ** 2 for xi in x)
    var_y = sum((yi - my) ** 2 for yi in y)
    if var_x == 0 or var_y == 0:
        return 0.0
    return cov / math.sqrt(var_x * var_y)

def stouffer_z(p_values: List[float]) -> float:
    """Combine p-values using Stouffer's Z method (one-tailed)."""
    z_scores = [normal_ppf(1 - p) for p in p_values]
    return sum(z_scores) / math.sqrt(len(z_scores))

# =============================================================================
# Main Verification
# =============================================================================

def verify_curve(p: int, b: int, r: int) -> Dict[str, Any]:
    """Verify all properties for a single curve."""
    a = 1
    p2 = p * p
    p3 = p * p * p
    
    # Find generator G
    G_x, G_y = find_generator(p, a, b, r)
    G = JPoint.from_affine(G_x, G_y, p)
    
    # Verify G has order r on F_p
    rG = jac_scalar_mul(r, G, a, p)
    assert rG.is_infinity(), f"Generator order check failed: rG != O"
    
    # Lift G to Z/p^3Z and verify lift-independence of r-torsion lift
    G_lifts = hensel_lift_point(G_x, G_y, a, b, p, 3)
    
    # Compute r-torsion lift for first 2 Hensel lifts and verify they match
    G_r_x, G_r_y = compute_r_torsion_lift(G_lifts[0][0], G_lifts[0][1], a, b, p, r, p3)
    x_r2, y_r2 = compute_r_torsion_lift(G_lifts[1][0], G_lifts[1][1], a, b, p, r, p3)
    assert (G_r_x, G_r_y) == (x_r2, y_r2), "r-torsion lift not lift-independent for G"
    
    # Verify [r]G_r = O in Z/p^3Z
    G_r = JPoint.from_affine(G_r_x, G_r_y, p3)
    rGr = jac_scalar_mul(r, G_r, a, p3)
    assert rGr.is_infinity(), f"r-torsion property failed for G: [r]G_r != O"
    
    N = (r - 1) // 2
    
    # Storage for statistics
    x1_values = []
    x2_values = []
    n_values = []
    neg_violations = 0
    lift_indep_violations = 0
    torsion_violations = 0
    
    progress_interval = max(1, N // 10)
    
    for n in range(1, N + 1):
        if n % progress_interval == 0:
            print(f"  Progress: n={n}/{N} (p={p})")
        
        # Compute P = [n]G on F_p
        P = jac_scalar_mul(n, G, a, p)
        P_x, P_y = P.to_affine(p)
        
        # Compute -P
        neg_P = jac_neg(P, p)
        neg_P_x, neg_P_y = neg_P.to_affine(p)
        
        # Get Hensel lifts for P and -P (first 2 each)
        P_lifts = hensel_lift_point(P_x, P_y, a, b, p, 3)
        neg_P_lifts = hensel_lift_point(neg_P_x, neg_P_y, a, b, p, 3)
        
        # Compute r-torsion lifts for first 2 Hensel lifts of P
        P_r_coords = []
        for x_lift, y_lift in P_lifts[:2]:
            x_r, y_r = compute_r_torsion_lift(x_lift, y_lift, a, b, p, r, p3)
            P_r_coords.append((x_r, y_r))
        
        # Check lift-independence
        if P_r_coords[0] != P_r_coords[1]:
            lift_indep_violations += 1
        
        # Use first lift for statistics
        x_r, y_r = P_r_coords[0]
        
        # Verify torsion property: [r]P_r = O
        P_r = JPoint.from_affine(x_r, y_r, p3)
        rPr = jac_scalar_mul(r, P_r, a, p3)
        if not rPr.is_infinity():
            torsion_violations += 1
        
        # Extract p-adic digits
        x0, x1, x2 = extract_padic_digits(x_r, p)
        
        # Store for statistics
        n_values.append(n)
        x1_values.append(x1)
        x2_values.append(x2)
        
        # Check negation invariance for x1, x2
        neg_P_r_coords = []
        for x_lift, y_lift in neg_P_lifts[:2]:
            x_r, y_r = compute_r_torsion_lift(x_lift, y_lift, a, b, p, r, p3)
            neg_P_r_coords.append((x_r, y_r))
        
        neg_x_r, _ = neg_P_r_coords[0]
        _, neg_x1, neg_x2 = extract_padic_digits(neg_x_r, p)
        if x1 != neg_x1 or x2 != neg_x2:
            neg_violations += 1
    
    # Statistical tests
    chi2, p_val = pearson_chi2_uniformity(x2_values, p, 5)
    
    rho1 = pearson_correlation(n_values, x1_values)
    rho2 = pearson_correlation(n_values, x2_values)
    rho12 = pearson_correlation(x1_values, x2_values)
    
    z1 = rho1 * math.sqrt(N)
    z2 = rho2 * math.sqrt(N)
    z12 = rho12 * math.sqrt(N)
    
    print(f"p={p}: torsion_viol={torsion_violations}, lift_viol={lift_indep_violations}, neg_viol={neg_violations}, chi2={chi2:.4f}, p={p_val:.6f}, z1={z1:.4f}, z2={z2:.4f}, z12={z12:.4f}")
    
    return {
        'p': p, 'b': b, 'r': r, 'N': N,
        'torsion_violations': torsion_violations,
        'lift_indep_violations': lift_indep_violations,
        'neg_violations': neg_violations,
        'chi2': chi2, 'p_value': p_val,
        'rho1': rho1, 'rho2': rho2, 'rho12': rho12,
        'z1': z1, 'z2': z2, 'z12': z12,
        'x1_values': x1_values, 'x2_values': x2_values, 'n_values': n_values,
    }

def main():
    primes = [251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313]
    
    print("Finding curve parameters...")
    curves = find_curve_params(primes)
    print(f"Found {len(curves)} curves:")
    for p, b, r in curves:
        print(f"  p={p}, b={b}, r={r}")
    
    all_results = []
    for p, b, r in curves:
        print(f"\nVerifying p={p}...")
        result = verify_curve(p, b, r)
        all_results.append(result)
    
    # Summary
    print(f"\n{'='*60}")
    print("SUMMARY")
    print(f"{'='*60}")
    
    total_torsion = sum(r['torsion_violations'] for r in all_results)
    total_lift = sum(r['lift_indep_violations'] for r in all_results)
    total_neg = sum(r['neg_violations'] for r in all_results)
    
    print(f"Total torsion violations: {total_torsion}")
    print(f"Total lift-independence violations: {total_lift}")
    print(f"Total negation violations: {total_neg}")
    
    print(f"\n{'p':>4} {'r':>6} {'chi2':>8} {'p-val':>8} {'z1':>8} {'z2':>8} {'z12':>8}")
    for res in all_results:
        print(f"{res['p']:>4} {res['r']:>6} {res['chi2']:>8.4f} {res['p_value']:>8.6f} {res['z1']:>8.4f} {res['z2']:>8.4f} {res['z12']:>8.4f}")
    
    all_chi2_pass = all(r['p_value'] > 0.01 for r in all_results)
    max_z1 = max(abs(r['z1']) for r in all_results)
    max_z2 = max(abs(r['z2']) for r in all_results)
    max_z12 = max(abs(r['z12']) for r in all_results)
    
    p_vals_rho1 = [2 * (1 - normal_cdf(abs(r['z1']))) for r in all_results]
    p_vals_rho2 = [2 * (1 - normal_cdf(abs(r['z2']))) for r in all_results]
    p_vals_rho12 = [2 * (1 - normal_cdf(abs(r['z12']))) for r in all_results]
    
    Z_stouffer_rho1 = stouffer_z(p_vals_rho1)
    Z_stouffer_rho2 = stouffer_z(p_vals_rho2)
    Z_stouffer_rho12 = stouffer_z(p_vals_rho12)
    
    print(f"\nHypothesis checks:")
    print(f"  All 12 curves chi2 p-value > 0.01: {all_chi2_pass}")
    print(f"  max |z1| = {max_z1:.4f} (threshold 3.5): {max_z1 <= 3.5}")
    print(f"  max |z2| = {max_z2:.4f} (threshold 3.5): {max_z2 <= 3.5}")
    print(f"  max |z12| = {max_z12:.4f} (threshold 3.5): {max_z12 <= 3.5}")
    print(f"  Pooled Stouffer Z (rho1): {Z_stouffer_rho1:.4f} (threshold 2.5): {abs(Z_stouffer_rho1) <= 2.5}")
    print(f"  Pooled Stouffer Z (rho2): {Z_stouffer_rho2:.4f} (threshold 2.5): {abs(Z_stouffer_rho2) <= 2.5}")
    print(f"  Pooled Stouffer Z (rho12): {Z_stouffer_rho12:.4f} (threshold 2.5): {abs(Z_stouffer_rho12) <= 2.5}")
    
    hypothesis_supported = (
        total_torsion == 0 and total_lift == 0 and total_neg == 0 and
        all_chi2_pass and
        max_z1 <= 3.5 and max_z2 <= 3.5 and max_z12 <= 3.5 and
        abs(Z_stouffer_rho1) <= 2.5 and abs(Z_stouffer_rho2) <= 2.5 and abs(Z_stouffer_rho12) <= 2.5
    )
    
    print(f"\n{'='*60}")
    if hypothesis_supported:
        print("HYPOTHESIS SUPPORTED")
    else:
        print("HYPOTHESIS REFUTED")
    print(f"{'='*60}")
    
    return all_results, hypothesis_supported

if __name__ == "__main__":
    results, supported = main()
    sys.exit(0 if supported else 1)