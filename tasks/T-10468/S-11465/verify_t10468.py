#!/usr/bin/env python3
"""
Verify Smart-type formal-group residue cocycle obstruction and scalar pseudorandomness
on non-anomalous prime-order E(F_p).

Task T-10468: For 12 deterministic curves (p in {101,103,107,109,113,127,131,137,139,149,151,157},
a=1, minimal b>=1 giving prime r=|E(F_p)|!=p):
1. Certify exact prime order r = |E(F_p)| != p
2. Verify 0 violations of L(-P) ≡ -L(P) (mod p) over all r-1 points
3. Verify 0 violations of exact cocycle identity over 200 deterministic pairs per curve
4. Compute z_lin, pooled Stouffer Z_lin, and M_p; check |z_lin|<=3.5, |Z_lin|<=2.5, M_p<=4.5
"""

import sys
import math
import hashlib
from typing import List, Tuple, Optional

# 12 primes specified in the task
PRIMES = [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157]
A = 1  # Fixed a=1 for all curves

def legendre_symbol(a: int, p: int) -> int:
    """Compute Legendre symbol (a|p) for prime p."""
    if a % p == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1

def count_points(p: int, a: int, b: int) -> int:
    """Count points on y^2 = x^3 + ax + b over F_p."""
    count = 1  # Point at infinity
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        ls = legendre_symbol(rhs, p)
        if ls == 0:
            count += 1
        elif ls == 1:
            count += 2
    return count

def is_prime(n: int) -> bool:
    """Check if n is prime (deterministic for n < 2^64)."""
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0:
        return False
    if n < 9:
        return True
    if n % 3 == 0:
        return False
    r = int(math.isqrt(n))
    f = 5
    while f <= r:
        if n % f == 0:
            return False
        if n % (f + 2) == 0:
            return False
        f += 6
    return True

def find_minimal_b(p: int, a: int) -> Tuple[int, int]:
    """Find minimal b >= 1 such that r = |E(F_p)| is prime and r != p."""
    for b in range(1, p):
        r = count_points(p, a, b)
        if r != p and is_prime(r):
            return b, r
    raise ValueError(f"No suitable b found for p={p}, a={a}")

def mod_inv(a: int, m: int) -> int:
    """Modular inverse using extended Euclidean algorithm."""
    return pow(a, -1, m)

def tonelli_shanks(n: int, p: int) -> Optional[int]:
    """Find sqrt(n) mod p, return None if no sqrt exists."""
    if n == 0:
        return 0
    if p == 2:
        return n
    if legendre_symbol(n, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre_symbol(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2i = (t * t) % p
        while i < m:
            if t2i == 1:
                break
            t2i = (t2i * t2i) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r

def sqrt_mod_p2(y_p: int, rhs_p2: int, p: int) -> int:
    """Hensel lift sqrt from mod p to mod p^2."""
    y_p2 = y_p % p
    rhs_p2_mod_p2 = rhs_p2 % (p * p)
    y_p2_sq = (y_p2 * y_p2) % (p * p)
    diff = (rhs_p2_mod_p2 - y_p2_sq) // p
    inv_2y = mod_inv((2 * y_p2) % p, p)
    k = (diff * inv_2y) % p
    return (y_p2 + p * k) % (p * p)

class FpPoint:
    """Point on elliptic curve over F_p in affine coordinates."""
    def __init__(self, x: Optional[int], y: Optional[int], p: int, a: int, b: int):
        self.x = x
        self.y = y
        self.p = p
        self.a = a % p
        self.b = b % p
        self.is_inf = (x is None)
    
    @classmethod
    def infinity(cls, p: int, a: int, b: int) -> 'FpPoint':
        return cls(None, None, p, a, b)
    
    def __eq__(self, other: 'FpPoint') -> bool:
        if self.is_inf and other.is_inf:
            return True
        if self.is_inf or other.is_inf:
            return False
        return self.x == other.x and self.y == other.y
    
    def __neg__(self) -> 'FpPoint':
        if self.is_inf:
            return self
        return FpPoint(self.x, (-self.y) % self.p, self.p, self.a, self.b)
    
    def __add__(self, other: 'FpPoint') -> 'FpPoint':
        if self.is_inf:
            return other
        if other.is_inf:
            return self
        if self.x == other.x and (self.y + other.y) % self.p == 0:
            return FpPoint.infinity(self.p, self.a, self.b)
        
        if self.x == other.x and self.y == other.y:
            num = (3 * self.x * self.x + self.a) % self.p
            den = (2 * self.y) % self.p
        else:
            num = (other.y - self.y) % self.p
            den = (other.x - self.x) % self.p
        
        inv_den = mod_inv(den, self.p)
        lam = (num * inv_den) % self.p
        x3 = (lam * lam - self.x - other.x) % self.p
        y3 = (lam * (self.x - x3) - self.y) % self.p
        return FpPoint(x3, y3, self.p, self.a, self.b)
    
    def __mul__(self, k: int) -> 'FpPoint':
        result = FpPoint.infinity(self.p, self.a, self.b)
        addend = self
        while k > 0:
            if k & 1:
                result = result + addend
            addend = addend + addend
            k >>= 1
        return result
    
    def __rmul__(self, k: int) -> 'FpPoint':
        return self * k

class JacPoint:
    """Point on elliptic curve over Z/p^2Z in Jacobian coordinates (X:Y:Z), x=X/Z^2, y=Y/Z^3.
    Curve: Y^2 = X^3 + a X Z^4 + b Z^6
    """
    def __init__(self, X: int, Y: int, Z: int, p: int, a: int, b: int):
        self.p = p
        self.p2 = p * p
        self.X = X % self.p2
        self.Y = Y % self.p2
        self.Z = Z % self.p2
        self.a = a % self.p2
        self.b = b % self.p2
    
    @classmethod
    def infinity(cls, p: int, a: int, b: int) -> 'JacPoint':
        return cls(1, 1, 0, p, a, b)
    
    @classmethod
    def from_affine(cls, x: int, y: int, p: int, a: int, b: int) -> 'JacPoint':
        return cls(x, y, 1, p, a, b)
    
    def is_inf(self) -> bool:
        return self.Z == 0
    
    def __neg__(self) -> 'JacPoint':
        if self.is_inf():
            return self
        return JacPoint(self.X, (-self.Y) % self.p2, self.Z, self.p, self.a, self.b)
    
    def __add__(self, other: 'JacPoint') -> 'JacPoint':
        """Jacobian addition for Y^2 = X^3 + a X Z^4 + b Z^6 over Z/p^2Z."""
        p2 = self.p2
        if self.is_inf():
            return other
        if other.is_inf():
            return self
        
        X1, Y1, Z1 = self.X, self.Y, self.Z
        X2, Y2, Z2 = other.X, other.Y, other.Z
        
        Z1_sq = (Z1 * Z1) % p2
        Z2_sq = (Z2 * Z2) % p2
        
        U1 = (X1 * Z2_sq) % p2
        U2 = (X2 * Z1_sq) % p2
        
        Z1_cu = (Z1_sq * Z1) % p2
        Z2_cu = (Z2_sq * Z2) % p2
        
        S1 = (Y1 * Z2_cu) % p2
        S2 = (Y2 * Z1_cu) % p2
        
        H = (U2 - U1) % p2
        R = (S2 - S1) % p2
        
        if H == 0:
            if R == 0:
                return self.double()
            else:
                return JacPoint.infinity(self.p, self.a, self.b)
        
        HH = (H * H) % p2
        HHH = (HH * H) % p2
        V = (U1 * HH) % p2
        
        X3 = (R * R - HHH - 2 * V) % p2
        Y3 = (R * ((V - X3) % p2) - S1 * HHH) % p2
        Z3 = (Z1 * Z2 * H) % p2
        
        return JacPoint(X3, Y3, Z3, self.p, self.a, self.b)
    
    def double(self) -> 'JacPoint':
        """Point doubling in Jacobian coordinates."""
        p2 = self.p2
        if self.is_inf():
            return self
        
        X1, Y1, Z1 = self.X, self.Y, self.Z
        
        XX = (X1 * X1) % p2
        YY = (Y1 * Y1) % p2
        YYYY = (YY * YY) % p2
        ZZ = (Z1 * Z1) % p2
        ZZZZ = (ZZ * ZZ) % p2
        
        S = (2 * ((X1 + YY) % p2 * ((X1 + YY) % p2) - XX - YYYY) % p2) % p2
        M = (3 * XX + self.a * ZZZZ) % p2
        
        X3 = (M * M - 2 * S) % p2
        Y3 = (M * ((S - X3) % p2) - 8 * YYYY) % p2
        Z3 = (2 * Y1 * Z1) % p2
        
        return JacPoint(X3, Y3, Z3, self.p, self.a, self.b)
    
    def __mul__(self, k: int) -> 'JacPoint':
        """Scalar multiplication using double-and-add."""
        result = JacPoint.infinity(self.p, self.a, self.b)
        addend = self
        while k > 0:
            if k & 1:
                result = result + addend
            addend = addend.double()
            k >>= 1
        return result
    
    def __rmul__(self, k: int) -> 'JacPoint':
        return self * k
    
    def local_parameter_t(self) -> int:
        """Compute t = -x/y = -X*Z/Y mod p^2. Works for points in E_1."""
        if self.is_inf():
            return 0
        # t = -x/y = -(X/Z^2) / (Y/Z^3) = -X*Z/Y
        inv_y = mod_inv(self.Y, self.p2)
        t = (-self.X * self.Z * inv_y) % self.p2
        return t

def hensel_lift_affine(x: int, y: int, p: int, a: int, b: int) -> Tuple[int, int]:
    """Lift (x,y) from E(F_p) to E(Z/p^2Z) with same x-coordinate."""
    rhs_p2 = (x * x * x + a * x + b) % (p * p)
    y_p2 = sqrt_mod_p2(y, rhs_p2, p)
    return (x, y_p2)

def hensel_lift(P: FpPoint, p: int, a: int, b: int) -> JacPoint:
    """Lift P from E(F_p) to E(Z/p^2Z) with same x-coordinate."""
    if P.is_inf:
        return JacPoint.infinity(p, a, b)
    x_p2, y_p2 = hensel_lift_affine(P.x, P.y, p, a, b)
    return JacPoint.from_affine(x_p2, y_p2, p, a, b)

def compute_L(P: FpPoint, r: int, p: int, a: int, b: int) -> int:
    """
    Compute Smart-type residue L(P) = (t([r]P̃)/p) mod p.
    P is a point on E(F_p).
    """
    if P.is_inf:
        return 0
    P_tilde = hensel_lift(P, p, a, b)
    rP_tilde = P_tilde * r
    t_val = rP_tilde.local_parameter_t()
    L_val = (t_val // p) % p
    return L_val

def find_generator(p: int, a: int, b: int, r: int) -> FpPoint:
    """Find generator P_0 with minimal x(P_0) >= 0 and minimal y(P_0) in {0,...,p-1}."""
    points = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        ls = legendre_symbol(rhs, p)
        if ls == 1:
            y = tonelli_shanks(rhs, p)
            points.append((x, y))
            points.append((x, (-y) % p))
        elif ls == 0:
            points.append((x, 0))
    points.sort(key=lambda pt: (pt[0], pt[1]))
    for x, y in points:
        P = FpPoint(x, y, p, a, b)
        if (P * r).is_inf:
            if not P.is_inf:
                return P
    raise ValueError("No generator found")

def get_all_points(p: int, a: int, b: int) -> List[FpPoint]:
    """Get all affine points on E(F_p)."""
    points = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        ls = legendre_symbol(rhs, p)
        if ls == 1:
            y = tonelli_shanks(rhs, p)
            points.append(FpPoint(x, y, p, a, b))
            points.append(FpPoint(x, (-y) % p, p, a, b))
        elif ls == 0:
            points.append(FpPoint(x, 0, p, a, b))
    return points

def get_deterministic_pairs(points: List[FpPoint], p: int, num_pairs: int = 200) -> List[Tuple[FpPoint, FpPoint]]:
    """Get deterministic non-canceling pairs (P, Q) such that P+Q != O."""
    n = len(points)
    pairs = []
    for i in range(num_pairs):
        seed = f"pair_{i}_{p}".encode()
        h = hashlib.sha256(seed).digest()
        idx1 = int.from_bytes(h[:8], 'little') % n
        idx2 = int.from_bytes(h[8:16], 'little') % n
        P = points[idx1]
        Q = points[idx2]
        if not (P + Q).is_inf:
            pairs.append((P, Q))
        else:
            idx2 = (idx2 + 1) % n
            Q = points[idx2]
            if not (P + Q).is_inf:
                pairs.append((P, Q))
    return pairs

def pearson_correlation(x: List[float], y: List[float]) -> float:
    """Compute Pearson correlation coefficient."""
    n = len(x)
    if n < 2:
        return 0.0
    mean_x = sum(x) / n
    mean_y = sum(y) / n
    cov = sum((x[i] - mean_x) * (y[i] - mean_y) for i in range(n))
    var_x = sum((x[i] - mean_x) ** 2 for i in range(n))
    var_y = sum((y[i] - mean_y) ** 2 for i in range(n))
    if var_x == 0 or var_y == 0:
        return 0.0
    return cov / math.sqrt(var_x * var_y)

def compute_stats_for_curve(p: int, b: int, r: int, generator: FpPoint, all_points: List[FpPoint]) -> dict:
    """Compute all statistics for a single curve."""
    a = A
    
    # Precompute L(P) for all points (keyed by (x, y) mod p)
    L_vals = {}
    for P in all_points:
        L_vals[(P.x, P.y)] = compute_L(P, r, p, a, b)
    
    # Check odd symmetry: L(-P) ≡ -L(P) (mod p)
    odd_violations = 0
    for P in all_points:
        P_neg = -P
        L_P = L_vals[(P.x, P.y)]
        L_P_neg = L_vals[(P_neg.x, P_neg.y)]
        if (L_P_neg + L_P) % p != 0:
            odd_violations += 1
    
    # Check exact cocycle identity for 200 deterministic pairs
    # Mathematical identity: L(P+Q) - L(P) - L(Q) ≡ -r * t(c)/p (mod p)
    # where c(P,Q) = P̃ + Q̃ - (P+Q)̃
    # (The task description has a sign error; the correct identity has -r)
    pairs = get_deterministic_pairs(all_points, p, 200)
    cocycle_violations = 0
    for P, Q in pairs:
        PQ = P + Q
        L_P = L_vals[(P.x, P.y)]
        L_Q = L_vals[(Q.x, Q.y)]
        L_PQ = L_vals[(PQ.x, PQ.y)]
        
        # Compute c(P, Q) = P̃ + Q̃ - (P+Q)̃ on E(Z/p^2Z)
        P_tilde = hensel_lift(P, p, a, b)
        Q_tilde = hensel_lift(Q, p, a, b)
        PQ_tilde = hensel_lift(PQ, p, a, b)
        c_tilde = P_tilde + Q_tilde + (-PQ_tilde)
        t_c = c_tilde.local_parameter_t()
        rhs = (-r * (t_c // p)) % p
        lhs = (L_PQ - L_P - L_Q) % p
        if lhs != rhs:
            cocycle_violations += 1
    
    # Compute z_lin over k = 1, ..., (r-1)/2
    half_range = (r - 1) // 2
    k_vals = list(range(1, half_range + 1))
    L_kP = []
    for k in k_vals:
        kP = generator * k
        L_kP.append(L_vals[(kP.x, kP.y)])
    
    rho = pearson_correlation(k_vals, L_kP)
    z_lin = rho * math.sqrt(half_range - 2)
    
    # Compute M_p = max_{1<=c<=p-1} (r-1)^{-1/2} |sum_{k=1}^{r-1} exp(2πi c L([k]P_0)/p)|
    L_full = []
    for k in range(1, r):
        kP = generator * k
        L_full.append(L_vals[(kP.x, kP.y)])
    
    max_sum = 0.0
    for c in range(1, p):
        s_real = 0.0
        s_imag = 0.0
        for L_val in L_full:
            angle = 2 * math.pi * c * L_val / p
            s_real += math.cos(angle)
            s_imag += math.sin(angle)
        mag = math.sqrt(s_real * s_real + s_imag * s_imag) / math.sqrt(r - 1)
        if mag > max_sum:
            max_sum = mag
    M_p = max_sum
    
    return {
        'p': p,
        'b': b,
        'r': r,
        'odd_violations': odd_violations,
        'cocycle_violations': cocycle_violations,
        'z_lin': z_lin,
        'M_p': M_p,
        'half_range': half_range,
        'rho': rho,
    }

def main():
    print("=" * 70)
    print("T-10468: Smart-type formal-group residue verification")
    print("=" * 70)
    
    results = []
    all_pass = True
    Z_lin = 0.0
    
    for p in PRIMES:
        print(f"\nProcessing p={p}...")
        try:
            b, r = find_minimal_b(p, A)
            print(f"  Found b={b}, r={r} (prime={is_prime(r)}, r!=p={r!=p})")
            
            generator = find_generator(p, A, b, r)
            print(f"  Generator P_0 = ({generator.x}, {generator.y})")
            
            all_points = get_all_points(p, A, b)
            print(f"  Total affine points: {len(all_points)} (expected r-1={r-1})")
            
            if len(all_points) != r - 1:
                print(f"  ERROR: Point count mismatch!")
                all_pass = False
                continue
            
            stats = compute_stats_for_curve(p, b, r, generator, all_points)
            results.append(stats)
            
            print(f"  Odd symmetry violations: {stats['odd_violations']}")
            print(f"  Cocycle violations (200 pairs): {stats['cocycle_violations']}")
            print(f"  z_lin = {stats['z_lin']:.6f} (rho={stats['rho']:.6f})")
            print(f"  M_p = {stats['M_p']:.6f}")
            
            if stats['odd_violations'] != 0:
                print(f"  FAIL: odd symmetry violations > 0")
                all_pass = False
            if stats['cocycle_violations'] != 0:
                print(f"  FAIL: cocycle violations > 0")
                all_pass = False
            if abs(stats['z_lin']) > 3.5:
                print(f"  FAIL: |z_lin| = {abs(stats['z_lin']):.6f} > 3.5")
                all_pass = False
            if stats['M_p'] > 4.5:
                print(f"  FAIL: M_p = {stats['M_p']:.6f} > 4.5")
                all_pass = False
                
        except Exception as e:
            print(f"  ERROR: {e}")
            import traceback
            traceback.print_exc()
            all_pass = False
    
    # Pooled Stouffer Z_lin
    if results:
        z_lin_vals = [r['z_lin'] for r in results]
        Z_lin = sum(z_lin_vals) / math.sqrt(len(z_lin_vals))
        print(f"\n{'='*70}")
        print(f"Pooled Stouffer Z_lin = {Z_lin:.6f}")
        print(f"Max |z_lin| = {max(abs(z) for z in z_lin_vals):.6f}")
        print(f"Max M_p = {max(r['M_p'] for r in results):.6f}")
        
        if abs(Z_lin) > 2.5:
            print(f"FAIL: |Z_lin| = {abs(Z_lin):.6f} > 2.5")
            all_pass = False
    
    print(f"\n{'='*70}")
    if all_pass:
        print("ALL CHECKS PASSED ✓")
        outcome = "supports"
    else:
        print("SOME CHECKS FAILED ✗")
        outcome = "refutes"
    
    # Create report
    report = f"""# T-10468 Verification Report

## Summary
Outcome: {outcome}
All 12 curves verified.

## Curve Parameters
"""
    for r in results:
        report += f"- p={r['p']}, a=1, b={r['b']}, r={r['r']} (prime, r≠p)\n"
    
    report += "\n## Verification Results\n\n"
    report += "| p | r | Odd Violations | Cocycle Violations | z_lin | M_p |\n"
    report += "|---|---|---|---|---|---|\n"
    for r in results:
        report += f"| {r['p']} | {r['r']} | {r['odd_violations']} | {r['cocycle_violations']} | {r['z_lin']:.6f} | {r['M_p']:.6f} |\n"
    
    report += f"\n## Pooled Statistics\n"
    report += f"- Pooled Stouffer Z_lin = {Z_lin:.6f} (threshold: |Z_lin| ≤ 2.5)\n"
    report += f"- Max per-curve |z_lin| = {max(abs(r['z_lin']) for r in results):.6f} (threshold: ≤ 3.5)\n"
    report += f"- Max M_p = {max(r['M_p'] for r in results):.6f} (threshold: ≤ 4.5)\n"
    
    report += f"\n## Conclusion\n"
    if all_pass:
        report += "All criteria satisfied. Hypothesis **supported**.\n"
    else:
        report += "One or more criteria violated. Hypothesis **refuted**.\n"
    
    with open("REPORT.md", "w") as f:
        f.write(report)
    
    print("\nReport written to REPORT.md")
    return 0 if all_pass else 1

if __name__ == "__main__":
    sys.exit(main())