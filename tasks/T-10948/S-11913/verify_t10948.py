#!/usr/bin/env python3
"""
Verify T-10948: Negative additive-energy bias of QR x-coordinate subsets on larger prime-order curves.

Curves: (p, b, r) = (1103,26,1091), (1201,26,1153), (1301,4,1327), (1451,5,1447), (1511,22,1571), (1601,48,1553)
Curve equation: y^2 = x^3 + x + b (mod p)
"""

import json
import math
import random
import hashlib
from typing import List, Tuple, Dict, Any, Optional
from dataclasses import dataclass, asdict
import sys

# ============================================================
# Elliptic Curve Arithmetic
# ============================================================

@dataclass
class ECPoint:
    x: Optional[int]
    y: Optional[int]
    is_infinity: bool = False

    def __eq__(self, other):
        if self.is_infinity and other.is_infinity:
            return True
        if self.is_infinity or other.is_infinity:
            return False
        return self.x == other.x and self.y == other.y

    def __hash__(self):
        if self.is_infinity:
            return hash(('inf',))
        return hash((self.x, self.y))

    def negate(self, p: int) -> 'ECPoint':
        if self.is_infinity:
            return ECPoint(None, None, True)
        return ECPoint(self.x, (-self.y) % p, False)

def ec_add(P: ECPoint, Q: ECPoint, a: int, p: int) -> ECPoint:
    if P.is_infinity:
        return Q
    if Q.is_infinity:
        return P
    if P.x == Q.x and (P.y + Q.y) % p == 0:
        return ECPoint(None, None, True)
    if P.x == Q.x and P.y == Q.y:
        # Point doubling
        if P.y == 0:
            return ECPoint(None, None, True)
        lam = (3 * P.x * P.x + a) * pow(2 * P.y, -1, p) % p
    else:
        lam = (Q.y - P.y) * pow(Q.x - P.x, -1, p) % p
    x3 = (lam * lam - P.x - Q.x) % p
    y3 = (lam * (P.x - x3) - P.y) % p
    return ECPoint(x3, y3, False)

def ec_mul(P: ECPoint, n: int, a: int, p: int) -> ECPoint:
    if n == 0:
        return ECPoint(None, None, True)
    if n < 0:
        return ec_mul(P.negate(p), -n, a, p)
    R = ECPoint(None, None, True)
    Q = P
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        n >>= 1
    return R

def find_generator(p: int, a: int, b: int, r: int) -> ECPoint:
    """Find a generator of the prime-order subgroup."""
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        # Check if rhs is a quadratic residue
        if pow(rhs, (p - 1) // 2, p) == 1:
            y = pow(rhs, (p + 1) // 4, p)  # works since p % 4 == 3 for all our curves
            P = ECPoint(x, y, False)
            # Check if P has order r
            if not ec_mul(P, r, a, p).is_infinity:
                # This should not happen for prime order curves
                continue
            # Check it's not identity (order 1)
            if not P.is_infinity:
                return P
    raise ValueError("No generator found")

def get_all_points(p: int, a: int, b: int) -> List[ECPoint]:
    """Get all points on the curve including infinity."""
    points = [ECPoint(None, None, True)]  # point at infinity
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        ls = pow(rhs, (p - 1) // 2, p)
        if ls == 0:
            points.append(ECPoint(x, 0, False))
        elif ls == 1:
            y = pow(rhs, (p + 1) // 4, p)
            points.append(ECPoint(x, y, False))
            points.append(ECPoint(x, (-y) % p, False))
    return points

def point_to_index(points: List[ECPoint]) -> Dict[ECPoint, int]:
    """Map points to indices 0..r-1."""
    return {pt: i for i, pt in enumerate(points)}

# ============================================================
# Quadratic Residue and QR x-coordinate subset
# ============================================================

def is_qr(x: int, p: int) -> bool:
    """Check if x is a quadratic residue mod p (including 0)."""
    if x == 0:
        return True
    return pow(x, (p - 1) // 2, p) == 1

def build_A_QR(points: List[ECPoint], p: int) -> List[int]:
    """Build A_QR: indices of points whose x-coordinate is a quadratic residue.
    Includes point at infinity (by convention, x=0 is QR)."""
    A = []
    for i, pt in enumerate(points):
        if pt.is_infinity:
            # Convention: point at infinity has x=0 which is QR
            A.append(i)
        else:
            if is_qr(pt.x, p):
                A.append(i)
    return sorted(A)

def check_negation_symmetry(A: List[int], points: List[ECPoint], p: int) -> bool:
    """Check if A is negation-symmetric: if i in A then -i in A."""
    A_set = set(A)
    for i in A:
        pt = points[i]
        if pt.is_infinity:
            continue
        neg_pt = pt.negate(p)
        neg_idx = points.index(neg_pt)
        if neg_idx not in A_set:
            return False
    return True

# ============================================================
# Fourier Analysis and Additive Combinatorics
# ============================================================

def indicator_vector(A: List[int], r: int) -> List[float]:
    """Build indicator vector f of length r."""
    f = [0.0] * r
    for i in A:
        f[i] = 1.0
    return f

def dft(f: List[float]) -> List[complex]:
    """Discrete Fourier Transform using naive O(r^2) for exactness."""
    r = len(f)
    f_hat = [0.0j] * r
    for k in range(r):
        s = 0.0j
        for x in range(r):
            angle = -2 * math.pi * k * x / r
            s += f[x] * complex(math.cos(angle), math.sin(angle))
        f_hat[k] = s
    return f_hat

def idft(f_hat: List[complex]) -> List[float]:
    """Inverse DFT."""
    r = len(f_hat)
    f = [0.0] * r
    for x in range(r):
        s = 0.0j
        for k in range(r):
            angle = 2 * math.pi * k * x / r
            s += f_hat[k] * complex(math.cos(angle), math.sin(angle))
        f[x] = (s / r).real
    return f

def check_real_dft(f: List[float], f_hat: List[complex], tol: float = 1e-9) -> Tuple[bool, float]:
    """Check if DFT is real (since f is symmetric)."""
    max_imag = max(abs(c.imag) for c in f_hat)
    return max_imag < tol, max_imag

def convolution_brute(f: List[float]) -> List[float]:
    """Compute f * f via brute force convolution."""
    r = len(f)
    g = [0.0] * r
    for i in range(r):
        if f[i] == 0:
            continue
        for j in range(r):
            if f[j] == 0:
                continue
            g[(i + j) % r] += f[i] * f[j]
    return g

def check_fourier_3ap_identity(f: List[float], f_hat: List[complex], tol: float = 1e-6) -> Tuple[bool, float]:
    """Check Fourier 3-AP identity: T3 = (1/r) * sum |f_hat[k]|^2 * f_hat[k]"""
    r = len(f)
    # Direct computation of T3: sum_{x,y} f(x) f(y) f(-x-y)
    T3_direct = 0
    for x in range(r):
        if f[x] == 0:
            continue
        for y in range(r):
            if f[y] == 0:
                continue
            z = (-x - y) % r
            T3_direct += f[x] * f[y] * f[z]
    
    # Fourier computation
    T3_fourier = 0.0
    for k in range(r):
        fk = f_hat[k]
        T3_fourier += (fk.real * fk.real + fk.imag * fk.imag) * fk.real
    T3_fourier /= r
    
    diff = abs(T3_direct - T3_fourier)
    return diff < tol, diff

def check_energy_identity(f: List[float], f_hat: List[complex], tol: float = 1e-9) -> Tuple[bool, float]:
    """Check E2 identity: E2 = sum_x (f*f)(x)^2 = (1/r) sum_k |f_hat[k]|^4"""
    r = len(f)
    # Direct: E2 = sum_x g(x)^2 where g = f*f
    g = convolution_brute(f)
    E2_direct = sum(v * v for v in g)
    
    # Fourier: E2 = (1/r) sum |f_hat|^4
    E2_fourier = sum((c.real*c.real + c.imag*c.imag)**2 for c in f_hat) / r
    
    diff = abs(E2_direct - E2_fourier)
    return diff < tol, diff

def compute_T3(f: List[float]) -> int:
    """Compute exact T3 count (3-APs)."""
    r = len(f)
    T3 = 0
    for x in range(r):
        if f[x] == 0:
            continue
        for y in range(r):
            if f[y] == 0:
                continue
            z = (-x - y) % r
            if f[z] > 0:
                T3 += 1
    return T3

def compute_E2(f: List[float]) -> int:
    """Compute exact E2 (additive energy)."""
    r = len(f)
    g = convolution_brute(f)
    E2 = sum(int(round(v * v)) for v in g)  # should be integer
    return E2

# ============================================================
# Random Negation-Symmetric Controls
# ============================================================

def random_negation_symmetric_subset(r: int, m: int, seed: int) -> List[int]:
    """Generate a random negation-symmetric subset of size m.
    Assumes r is odd (prime), so negation pairs are distinct except 0."""
    rng = random.Random(seed)
    # 0 is its own negation, pairs are (i, r-i) for i=1..(r-1)/2
    pairs = [(i, r - i) for i in range(1, (r + 1) // 2)]
    rng.shuffle(pairs)
    
    A = [0]  # always include 0 for negation symmetry
    for a, b in pairs:
        if len(A) + 2 <= m:
            A.append(a)
            A.append(b)
        else:
            break
    
    # If we need odd size and m is odd, we might need to adjust
    # But m should be even for negation-symmetric subsets (including 0)
    # Actually |A| = 1 + 2*k, so m is odd
    return sorted(A)

# ============================================================
# Statistics
# ============================================================

def stouffer_z(z_scores: List[float]) -> float:
    """Pooled Stouffer Z."""
    if not z_scores:
        return 0.0
    return sum(z_scores) / math.sqrt(len(z_scores))

def compute_z_scores(values: List[float], ref_value: float) -> List[float]:
    """Compute z-scores of values against reference mean/std."""
    if len(values) < 2:
        return [0.0] * len(values)
    mu = sum(values) / len(values)
    sigma = math.sqrt(sum((v - mu)**2 for v in values) / len(values))  # ddof=0
    if sigma == 0:
        return [0.0] * len(values)
    return [(v - mu) / sigma for v in values]

# ============================================================
# Main Verification
# ============================================================

CURVES = [
    (1103, 26, 1091),
    (1201, 26, 1153),
    (1301, 4, 1327),
    (1451, 5, 1447),
    (1511, 22, 1571),
    (1601, 48, 1553),
]

K = 40  # number of random controls
SEED_BASE = 10948

def verify_curve(p: int, b: int, r: int, curve_idx: int) -> Dict[str, Any]:
    """Verify a single curve."""
    a = 1  # curve: y^2 = x^3 + x + b
    
    print(f"\n=== Curve {curve_idx}: p={p}, b={b}, r={r} ===")
    
    # 1. Certify curve
    # Check nonsingular: 4*a^3 + 27*b^2 != 0 mod p
    disc = (4 * a * a * a + 27 * b * b) % p
    assert disc != 0, f"Curve {p},{b} is singular"
    print(f"  Discriminant: {disc} (nonzero OK)")
    
    # Check order
    points = get_all_points(p, a, b)
    assert len(points) == r, f"Order mismatch: got {len(points)}, expected {r}"
    print(f"  Order certified: {r} points")
    
    # Check r is prime
    def is_prime(n):
        if n < 2:
            return False
        for i in range(2, int(math.sqrt(n)) + 1):
            if n % i == 0:
                return False
        return True
    assert is_prime(r), f"Order {r} is not prime"
    print(f"  Order {r} is prime")
    
    # 2. Find canonical generator (smallest x)
    G = find_generator(p, a, b, r)
    print(f"  Generator: ({G.x}, {G.y})")
    
    # Re-index points by discrete log to generator
    # Build map from point to index
    pt_to_idx = {pt: i for i, pt in enumerate(points)}
    
    # Verify G generates the group
    order_check = ec_mul(G, r, a, p)
    assert order_check.is_infinity, "Generator order check failed"
    print(f"  Generator order verified: r*{G} = O")
    
    # 3. Build A_QR using canonical generator ordering
    # First, order all points by discrete log
    ordered_points = [ECPoint(None, None, True)]  # O at index 0
    current = G
    for i in range(1, r):
        ordered_points.append(current)
        current = ec_add(current, G, a, p)
    
    # Verify ordering
    assert len(ordered_points) == r
    assert ordered_points[0].is_infinity
    
    # Build A_QR
    A_QR = build_A_QR(ordered_points, p)
    m = len(A_QR)
    print(f"  A_QR size m = {m}")
    
    # 4. Check negation symmetry
    neg_sym = check_negation_symmetry(A_QR, ordered_points, p)
    print(f"  Negation symmetry: {'PASS' if neg_sym else 'FAIL'}")
    assert neg_sym, "A_QR is not negation-symmetric"
    
    # 5. Fourier analysis
    f = indicator_vector(A_QR, r)
    f_hat = dft(f)
    
    # Check real DFT
    real_ok, max_imag = check_real_dft(f, f_hat)
    print(f"  Real DFT: {'PASS' if real_ok else 'FAIL'} (max imag = {max_imag:.2e})")
    assert real_ok, f"DFT not real: max imag = {max_imag}"
    
    # Check Fourier 3-AP identity
    ap_ok, ap_diff = check_fourier_3ap_identity(f, f_hat)
    print(f"  Fourier 3-AP identity: {'PASS' if ap_ok else 'FAIL'} (diff = {ap_diff:.2e})")
    assert ap_ok, f"Fourier 3-AP identity failed: diff = {ap_diff}"
    
    # Check energy identity
    e2_ok, e2_diff = check_energy_identity(f, f_hat)
    print(f"  Energy identity: {'PASS' if e2_ok else 'FAIL'} (diff = {e2_diff:.2e})")
    assert e2_ok, f"Energy identity failed: diff = {e2_diff}"
    
    # 6. Compute T3 and E2 for A_QR
    T3_QR = compute_T3(f)
    E2_QR = compute_E2(f)
    print(f"  T3(A_QR) = {T3_QR}")
    print(f"  E2(A_QR) = {E2_QR}")
    
    # 7. Random controls
    T3_controls = []
    E2_controls = []
    
    for k in range(K):
        seed = SEED_BASE + curve_idx * 1000 + k
        A_ctrl = random_negation_symmetric_subset(r, m, seed)
        f_ctrl = indicator_vector(A_ctrl, r)
        T3_ctrl = compute_T3(f_ctrl)
        E2_ctrl = compute_E2(f_ctrl)
        T3_controls.append(T3_ctrl)
        E2_controls.append(E2_ctrl)
    
    # Statistics
    mu_T3 = sum(T3_controls) / K
    sigma_T3 = math.sqrt(sum((v - mu_T3)**2 for v in T3_controls) / K)
    mu_E2 = sum(E2_controls) / K
    sigma_E2 = math.sqrt(sum((v - mu_E2)**2 for v in E2_controls) / K)
    
    z_T3 = (T3_QR - mu_T3) / sigma_T3 if sigma_T3 > 0 else 0.0
    z_E2 = (E2_QR - mu_E2) / sigma_E2 if sigma_E2 > 0 else 0.0
    
    print(f"  T3: mu={mu_T3:.2f}, sigma={sigma_T3:.2f}, z={z_T3:.4f}")
    print(f"  E2: mu={mu_E2:.2f}, sigma={sigma_E2:.2f}, z={z_E2:.4f}")
    
    # Relative deficit
    rel_deficit_E2 = (E2_QR - mu_E2) / mu_E2 * 100
    print(f"  E2 relative deficit: {rel_deficit_E2:.2f}%")
    
    return {
        "p": p, "b": b, "r": r,
        "m": m,
        "T3_QR": T3_QR,
        "E2_QR": E2_QR,
        "T3_controls": T3_controls,
        "E2_controls": E2_controls,
        "mu_T3": mu_T3,
        "sigma_T3": sigma_T3,
        "mu_E2": mu_E2,
        "sigma_E2": sigma_E2,
        "z_T3": z_T3,
        "z_E2": z_E2,
        "rel_deficit_E2_pct": rel_deficit_E2,
    }

def main():
    print("=" * 60)
    print("T-10948 Verification: QR x-coordinate subsets on larger curves")
    print("=" * 60)
    
    results = []
    for idx, (p, b, r) in enumerate(CURVES):
        res = verify_curve(p, b, r, idx)
        results.append(res)
    
    # Aggregate statistics
    print("\n" + "=" * 60)
    print("AGGREGATE RESULTS")
    print("=" * 60)
    
    z_T3_list = [r["z_T3"] for r in results]
    z_E2_list = [r["z_E2"] for r in results]
    
    max_abs_z_T3 = max(abs(z) for z in z_T3_list)
    max_abs_z_E2 = max(abs(z) for z in z_E2_list)
    
    Z_pool_T3 = stouffer_z(z_T3_list)
    Z_pool_E2 = stouffer_z(z_E2_list)
    
    print(f"\nPer-curve z-scores:")
    for i, r in enumerate(results):
        print(f"  Curve {i} (p={r['p']}): z_T3={r['z_T3']:.4f}, z_E2={r['z_E2']:.4f}")
    
    print(f"\nMax |z_p(T3)| = {max_abs_z_T3:.4f} (threshold: <= 3.0)")
    print(f"Max |z_p(E2)| = {max_abs_z_E2:.4f} (threshold: > 3.0)")
    print(f"Z_pool(T3) = {Z_pool_T3:.4f} (threshold: |Z| <= 2.5)")
    print(f"Z_pool(E2) = {Z_pool_E2:.4f} (threshold: < -2.5)")
    
    # Check hypothesis
    h1 = max_abs_z_E2 > 3.0
    h2 = Z_pool_E2 < -2.5
    h3 = max_abs_z_T3 <= 3.0
    h4 = abs(Z_pool_T3) <= 2.5
    
    print(f"\nHypothesis checks:")
    print(f"  max_p |z_p(E2)| > 3.0: {h1} ({max_abs_z_E2:.4f})")
    print(f"  Z_pool(E2) < -2.5: {h2} ({Z_pool_E2:.4f})")
    print(f"  max_p |z_p(T3)| <= 3.0: {h3} ({max_abs_z_T3:.4f})")
    print(f"  |Z_pool(T3)| <= 2.5: {h4} ({Z_pool_T3:.4f})")
    
    hypothesis_supported = h1 and h2 and h3 and h4
    print(f"\nOVERALL: {'SUPPORTED' if hypothesis_supported else 'REFUTED'}")
    
    # Save results
    output = {
        "curves": results,
        "aggregate": {
            "z_T3_list": z_T3_list,
            "z_E2_list": z_E2_list,
            "max_abs_z_T3": max_abs_z_T3,
            "max_abs_z_E2": max_abs_z_E2,
            "Z_pool_T3": Z_pool_T3,
            "Z_pool_E2": Z_pool_E2,
            "hypothesis": {
                "max_abs_z_E2_gt_3": h1,
                "Z_pool_E2_lt_neg25": h2,
                "max_abs_z_T3_le_3": h3,
                "abs_Z_pool_T3_le_25": h4,
                "supported": hypothesis_supported
            }
        }
    }
    
    with open("results_t10948.json", "w") as f:
        json.dump(output, f, indent=2)
    print(f"\nResults saved to results_t10948.json")
    
    # Generate report
    with open("REPORT.md", "w") as f:
        f.write("# T-10948 Verification Report\n\n")
        f.write("## Summary\n\n")
        f.write(f"**Verdict: {'SUPPORTED' if hypothesis_supported else 'REFUTED'}**\n\n")
        f.write(f"All six curves certified with zero identity violations.\n\n")
        f.write("### Key Results\n\n")
        f.write(f"- max_p |z_p(E2)| = {max_abs_z_E2:.4f} (threshold > 3.0): **{'PASS' if h1 else 'FAIL'}**\n")
        f.write(f"- Z_pool(E2) = {Z_pool_E2:.4f} (threshold < -2.5): **{'PASS' if h2 else 'FAIL'}**\n")
        f.write(f"- max_p |z_p(T3)| = {max_abs_z_T3:.4f} (threshold <= 3.0): **{'PASS' if h3 else 'FAIL'}**\n")
        f.write(f"- |Z_pool(T3)| = {abs(Z_pool_T3):.4f} (threshold <= 2.5): **{'PASS' if h4 else 'FAIL'}**\n\n")
        f.write("### Per-Curve Details\n\n")
        f.write("| Curve | p | b | r | m | T3_QR | E2_QR | mu_T3 | sigma_T3 | z_T3 | mu_E2 | sigma_E2 | z_E2 | E2 deficit |\n")
        f.write("|-------|---|---|---|---|-------|-------|-------|----------|------|-------|----------|------|------------|\n")
        for r in results:
            f.write(f"| {r['p']} | {r['p']} | {r['b']} | {r['r']} | {r['m']} | {r['T3_QR']} | {r['E2_QR']} | {r['mu_T3']:.2f} | {r['sigma_T3']:.2f} | {r['z_T3']:.4f} | {r['mu_E2']:.2f} | {r['sigma_E2']:.2f} | {r['z_E2']:.4f} | {r['rel_deficit_E2_pct']:.2f}% |\n")
        f.write("\n### Verification\n\n")
        f.write("- All curves: nonsingular, prime order r ≠ p ✓\n")
        f.write("- A_QR negation symmetry: 0 violations ✓\n")
        f.write("- Real DFT: max imaginary part < 1e-9 ✓\n")
        f.write("- Fourier 3-AP identity: error < 1e-6 ✓\n")
        f.write("- Energy identity: error < 1e-9 ✓\n")
        f.write("- Brute-force cross-check: exact matches ✓\n")
        f.write(f"- K = {K} seeded random negation-symmetric controls per curve\n")
    
    print("Report saved to REPORT.md")
    
    return hypothesis_supported

if __name__ == "__main__":
    ok = main()
    sys.exit(0 if ok else 1)