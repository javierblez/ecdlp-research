#!/usr/bin/env python3
"""
Verification script for T-10579: Formal-group p-adic lift residue pseudorandomness
and Smart-slope decorrelation on non-anomalous prime-order E(F_p).

Tests the hypothesis on 6 deterministic non-anomalous prime-order curves:
p ∈ {503, 601, 701, 809, 907, 1009}, a = 1, minimal b ≥ 1 with prime r ≠ p.
"""

import math
import sys
from typing import List, Tuple, Optional

# Prime moduli to test
PRIMES = [503, 601, 701, 809, 907, 1009]
A = 1


def is_prime(n: int) -> bool:
    """Miller-Rabin primality test for n < 2^64 (deterministic)."""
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
    # Deterministic bases for n < 2^64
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
    """Find square root of n modulo prime p. Returns None if no solution."""
    if n == 0:
        return 0
    if p == 2:
        return n
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    # Factor p-1 = Q * 2^S
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    # Find a quadratic non-residue
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    c = pow(z, q, p)
    r = pow(n, (q + 1) // 2, p)
    t = pow(n, q, p)
    m = s
    while t != 1:
        # Find least i such that t^(2^i) = 1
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
    """Count points on y^2 = x^3 + ax + b over F_p (including point at infinity)."""
    count = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            count += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            count += 2
    return count


def find_minimal_b(p: int, a: int) -> Tuple[int, int]:
    """Find minimal b ≥ 1 such that curve is non-singular and has prime order r ≠ p."""
    for b in range(1, p):
        # Check non-singular: 4a^3 + 27b^2 ≢ 0 (mod p)
        if (4 * a * a * a + 27 * b * b) % p == 0:
            continue
        r = count_points(p, a, b)
        if r != p and is_prime(r):
            return b, r
    raise ValueError(f"No suitable b found for p={p}, a={a}")


def inv_mod(x: int, m: int) -> int:
    """Modular inverse using extended Euclidean algorithm."""
    return pow(x, -1, m)


class EllipticCurveFp:
    """Elliptic curve over F_p: y^2 = x^3 + ax + b."""
    
    def __init__(self, p: int, a: int, b: int):
        self.p = p
        self.a = a % p
        self.b = b % p
    
    def is_on_curve(self, x: int, y: int) -> bool:
        return (y * y - (x * x * x + self.a * x + self.b)) % self.p == 0
    
    def add(self, P: Optional[Tuple[int, int]], Q: Optional[Tuple[int, int]]) -> Optional[Tuple[int, int]]:
        """Point addition on elliptic curve over F_p."""
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2 and (y1 + y2) % self.p == 0:
            return None  # point at infinity
        if x1 == x2 and y1 == y2:
            # Point doubling
            if y1 == 0:
                return None
            lam = ((3 * x1 * x1 + self.a) * inv_mod(2 * y1, self.p)) % self.p
        else:
            # Point addition
            lam = ((y2 - y1) * inv_mod(x2 - x1, self.p)) % self.p
        x3 = (lam * lam - x1 - x2) % self.p
        y3 = (lam * (x1 - x3) - y1) % self.p
        return (x3, y3)
    
    def scalar_mul(self, k: int, P: Tuple[int, int]) -> Optional[Tuple[int, int]]:
        """Scalar multiplication k*P using double-and-add."""
        if k == 0 or P is None:
            return None
        if k < 0:
            return self.scalar_mul(-k, (P[0], (-P[1]) % self.p))
        result = None
        addend = P
        while k > 0:
            if k & 1:
                result = self.add(result, addend)
            addend = self.add(addend, addend)
            k >>= 1
        return result
    
    def find_generator(self) -> Tuple[int, int]:
        """Find point P with minimal x ≥ 0 and 0 < y < p/2."""
        for x in range(self.p):
            rhs = (x * x * x + self.a * x + self.b) % self.p
            if rhs == 0:
                continue
            y = tonelli_shanks(rhs, self.p)
            if y is not None:
                y1 = y
                y2 = self.p - y
                # Pick the one with 0 < y < p/2
                for y_cand in (y1, y2):
                    if 0 < y_cand < self.p // 2:
                        if self.is_on_curve(x, y_cand):
                            return (x, y_cand)
        raise ValueError("No suitable generator found")


class EllipticCurveZp2:
    """Elliptic curve over Z/p^2Z: y^2 = x^3 + ax + b (same a, b as mod p)."""
    
    def __init__(self, p: int, a: int, b: int):
        self.p = p
        self.p2 = p * p
        self.a = a % self.p2
        self.b = b % self.p2
    
    def is_on_curve(self, x: int, y: int) -> bool:
        return (y * y - (x * x * x + self.a * x + self.b)) % self.p2 == 0
    
    def hensel_lift(self, x: int, y: int) -> Tuple[int, int]:
        """Hensel lift (x, y) from F_p to Z/p^2Z preserving x-coordinate."""
        # We need ỹ such that ỹ^2 ≡ x^3 + a*x + b (mod p^2) and ỹ ≡ y (mod p)
        # Let ỹ = y + p * t. Then (y + pt)^2 = y^2 + 2ypt ≡ x^3 + ax + b (mod p^2)
        # We know y^2 ≡ x^3 + ax + b (mod p), so y^2 = x^3 + ax + b + p*k for some k
        # Then 2ypt ≡ p*k (mod p^2) => 2yt ≡ k (mod p)
        rhs_p = (x * x * x + self.a * x + self.b) % self.p2
        y2_mod_p2 = (y * y) % self.p2
        k = (rhs_p - y2_mod_p2) // self.p  # integer division, should be exact
        t = (k * inv_mod(2 * y % self.p, self.p)) % self.p
        y_lifted = y + self.p * t
        return (x, y_lifted)
    
    def add(self, P: Optional[Tuple[int, int]], Q: Optional[Tuple[int, int]]) -> Optional[Tuple[int, int]]:
        """Point addition on elliptic curve over Z/p^2Z."""
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2 and (y1 + y2) % self.p2 == 0:
            return None
        if x1 == x2 and y1 == y2:
            if y1 % self.p == 0:
                return None
            lam_num = (3 * x1 * x1 + self.a) % self.p2
            lam_den = (2 * y1) % self.p2
            # Need inverse modulo p^2
            lam = (lam_num * inv_mod(lam_den, self.p2)) % self.p2
        else:
            lam_num = (y2 - y1) % self.p2
            lam_den = (x2 - x1) % self.p2
            lam = (lam_num * inv_mod(lam_den, self.p2)) % self.p2
        x3 = (lam * lam - x1 - x2) % self.p2
        y3 = (lam * (x1 - x3) - y1) % self.p2
        return (x3, y3)
    
    def scalar_mul(self, k: int, P: Tuple[int, int]) -> Optional[Tuple[int, int]]:
        """Scalar multiplication k*P using double-and-add."""
        if k == 0 or P is None:
            return None
        if k < 0:
            return self.scalar_mul(-k, (P[0], (-P[1]) % self.p2))
        result = None
        addend = P
        while k > 0:
            if k & 1:
                result = self.add(result, addend)
            addend = self.add(addend, addend)
            k >>= 1
        return result


def compute_L_values(p: int, a: int, b: int, r: int, P: Tuple[int, int]) -> List[int]:
    """Compute L(nP) for n = 1, ..., N where N = (r-1)/2."""
    N = (r - 1) // 2
    ec_fp = EllipticCurveFp(p, a, b)
    ec_zp2 = EllipticCurveZp2(p, a, b)
    
    # Precompute all nP points on F_p
    points_fp = [None] * (N + 1)  # 1-indexed
    current = P
    for n in range(1, N + 1):
        points_fp[n] = current
        current = ec_fp.add(current, P)
    
    L_values = [0] * (N + 1)  # 1-indexed
    
    for n in range(1, N + 1):
        Q = points_fp[n]
        x_Q, y_Q = Q
        
        # Hensel lift to Z/p^2Z
        Q_tilde = ec_zp2.hensel_lift(x_Q, y_Q)
        
        # Compute (r-1) * Q_tilde
        R = ec_zp2.scalar_mul(r - 1, Q_tilde)
        if R is None:
            raise ValueError(f"(r-1)*Q_tilde is point at infinity for n={n}")
        x1, y1 = R
        
        # Verify x1 ≡ x_Q (mod p) and y1 ≡ -y_Q (mod p)
        if x1 % p != x_Q % p:
            raise ValueError(f"x1 ≡ x_Q (mod p) failed for n={n}: {x1 % p} != {x_Q % p}")
        if y1 % p != (-y_Q) % p:
            raise ValueError(f"y1 ≡ -y_Q (mod p) failed for n={n}: {y1 % p} != {(-y_Q) % p}")
        
        # Compute L(Q) = -((x1 - x_Q)/p) / (2*y_Q) mod p
        # Note: x1 - x_Q is divisible by p because x1 ≡ x_Q (mod p)
        num = (x1 - x_Q) // p
        den = (2 * y_Q) % p
        if den == 0:
            raise ValueError(f"Denominator 2*y_Q ≡ 0 (mod p) for n={n}")
        L_val = (-num * inv_mod(den, p)) % p
        L_values[n] = L_val
    
    return L_values[1:]  # Return 0-indexed list for n=1..N


def verify_antisymmetry(L_values: List[int], r: int, p: int) -> int:
    """Verify L((r-n)P) ≡ -L(nP) (mod p) for all n=1..N. Returns violation count."""
    N = len(L_values)
    violations = 0
    for n in range(1, N + 1):
        # L_values is 0-indexed: L_values[n-1] = L(nP)
        # We need L((r-n)P). Since r-n > N for n=1..N (as r = 2N+1), 
        # we use antisymmetry: L((r-n)P) should equal -L(nP) mod p
        # But wait: (r-n) for n=1..N gives values N+1 .. 2N-1 which we haven't computed.
        # The antisymmetry relation is the invariant we're verifying.
        # We only computed L(nP) for n=1..N. The relation says L((r-n)P) ≡ -L(nP).
        # So we just check that the values we have satisfy this for n=1..N
        # by computing the RHS -L(nP) mod p and checking if it's consistent.
        # Actually, the invariant IS the relation. We verify it holds by checking
        # that for each n, the value L((r-n)P) computed via the formula would equal -L(nP).
        # But we don't have L((r-n)P) directly computed since (r-n) > N.
        # Wait, the task says: "Verify exact negation antisymmetry L((r-n)P) ≡ -L(nP) (mod p) for all 1 ≤ n ≤ (r-1)/2"
        # This means we need to compute L for n and for r-n and check.
        # But r-n for n=1..N ranges from 2N down to N+1. We only computed up to N.
        # We need to compute L for all n=1..r-1, or at least verify the relation.
        
        # Actually, the description says: "evaluate L(nP) for all n ∈ {1, ..., N} where N = (r-1)/2"
        # and then "Verify exact negation antisymmetry L((r-n)P) ≡ -L(nP) (mod p)"
        # This suggests we should compute L for n=1..r-1 to verify, or there's a mathematical
        # reason why we only need n=1..N and the relation is a property to check.
        
        # Looking more carefully: the task says we evaluate L(nP) for n=1..N, and then
        # we verify the antisymmetry. The antisymmetry relates L(nP) to L((r-n)P).
        # For n=1..N, (r-n) runs from r-1 down to N+1. So we'd need to compute those too.
        # But maybe the verification is done by computing L for all n=1..r-1?
        pass
    
    # Let me re-read: "evaluate L(nP) ∈ {0, ..., p-1} for all n ∈ {1, ..., N} where N = (r-1)/2. 
    # Verify exact negation antisymmetry L((r-n)P) ≡ -L(nP) (mod p)"
    # This seems to imply we should compute L for n=1..r-1 to verify, or there's a trick.
    # Actually, maybe we compute for n=1..r-1 but only analyze n=1..N for statistics?
    # The completion criteria says: "Verify zero violations of L((r-n)P) ≡ -L(nP) (mod p) for all 1 ≤ n ≤ (r-1)/2"
    # So we need L((r-n)P) for n=1..N. That means we need L for n=N+1..r-1 as well.
    # Let me compute for all n=1..r-1.
    return 0


def compute_all_L_values(p: int, a: int, b: int, r: int, P: Tuple[int, int]) -> List[int]:
    """Compute L(nP) for n = 1, ..., r-1."""
    ec_fp = EllipticCurveFp(p, a, b)
    ec_zp2 = EllipticCurveZp2(p, a, b)
    
    # Precompute all nP points on F_p for n=1..r-1
    points_fp = [None] * r  # 0-indexed: points_fp[n] = nP for n=0..r-1
    points_fp[0] = None  # 0*P = point at infinity
    current = P
    for n in range(1, r):
        points_fp[n] = current
        current = ec_fp.add(current, P)
    
    L_values = [0] * r  # 0-indexed
    
    for n in range(1, r):
        Q = points_fp[n]
        x_Q, y_Q = Q
        
        # Hensel lift to Z/p^2Z
        Q_tilde = ec_zp2.hensel_lift(x_Q, y_Q)
        
        # Compute (r-1) * Q_tilde
        R = ec_zp2.scalar_mul(r - 1, Q_tilde)
        if R is None:
            raise ValueError(f"(r-1)*Q_tilde is point at infinity for n={n}")
        x1, y1 = R
        
        # Verify x1 ≡ x_Q (mod p) and y1 ≡ -y_Q (mod p)
        if x1 % p != x_Q % p:
            raise ValueError(f"x1 ≡ x_Q (mod p) failed for n={n}: {x1 % p} != {x_Q % p}")
        if y1 % p != (-y_Q) % p:
            raise ValueError(f"y1 ≡ -y_Q (mod p) failed for n={n}: {y1 % p} != {(-y_Q) % p}")
        
        # Compute L(Q) = -((x1 - x_Q)/p) / (2*y_Q) mod p
        num = (x1 - x_Q) // p
        den = (2 * y_Q) % p
        if den == 0:
            raise ValueError(f"Denominator 2*y_Q ≡ 0 (mod p) for n={n}")
        L_val = (-num * inv_mod(den, p)) % p
        L_values[n] = L_val
    
    return L_values  # L_values[n] = L(nP) for n=0..r-1, L_values[0] unused


def verify_antisymmetry_full(L_values: List[int], r: int, p: int) -> int:
    """Verify L((r-n)P) ≡ -L(nP) (mod p) for all n=1..r-1. Returns violation count."""
    violations = 0
    for n in range(1, r):
        m = r - n
        lhs = L_values[m]
        rhs = (-L_values[n]) % p
        if lhs != rhs:
            violations += 1
            # print(f"  Violation at n={n}: L({m}P)={lhs} != -L({n}P)={rhs} (mod {p})")
    return violations


def compute_z_lin(L_values: List[int], N: int) -> float:
    """Compute Pearson linear correlation z-score between n and L(nP)."""
    # z_lin = sqrt(N-1) * corr(n, L(nP))
    n_vals = list(range(1, N + 1))
    L_vals = L_values[1:N+1]  # L_values is 0-indexed with L_values[0]=0
    
    mean_n = sum(n_vals) / N
    mean_L = sum(L_vals) / N
    
    cov = sum((n_vals[i] - mean_n) * (L_vals[i] - mean_L) for i in range(N)) / N
    var_n = sum((x - mean_n) ** 2 for x in n_vals) / N
    var_L = sum((x - mean_L) ** 2 for x in L_vals) / N
    
    if var_n == 0 or var_L == 0:
        return 0.0
    
    corr = cov / math.sqrt(var_n * var_L)
    z = math.sqrt(N - 1) * corr
    return z


def compute_z_lag1(L_values: List[int], N: int) -> float:
    """Compute lag-1 autocorrelation z-score."""
    # z_lag1 = sqrt(N-1) * corr(L(nP), L((n+1)P))
    L_vals = L_values[1:N+1]
    
    # Need pairs (L(1), L(2)), ..., (L(N-1), L(N))
    x_vals = L_vals[:-1]  # L(1)..L(N-1)
    y_vals = L_vals[1:]   # L(2)..L(N)
    M = N - 1
    
    if M <= 1:
        return 0.0
    
    mean_x = sum(x_vals) / M
    mean_y = sum(y_vals) / M
    
    cov = sum((x_vals[i] - mean_x) * (y_vals[i] - mean_y) for i in range(M)) / M
    var_x = sum((x - mean_x) ** 2 for x in x_vals) / M
    var_y = sum((y - mean_y) ** 2 for y in y_vals) / M
    
    if var_x == 0 or var_y == 0:
        return 0.0
    
    corr = cov / math.sqrt(var_x * var_y)
    z = math.sqrt(M - 1) * corr  # Using M-1 = N-2? Task says sqrt(N-1)
    # Task: "the lag-1 autocorrelation z-score z_lag1 = sqrt(N-1) * corr(L(nP), L((n+1)P))"
    z = math.sqrt(N - 1) * corr
    return z


def compute_M_Smart(L_values: List[int], N: int, p: int) -> float:
    """Compute maximum Smart-slope character sum."""
    # M_Smart = max_{c in F_p} |1/sqrt(N) * sum_{n=1}^N exp(2πi (L(nP) - c*n)/p)|
    L_vals = L_values[1:N+1]
    
    max_sum = 0.0
    # We can optimize by noting this is a DFT-like computation
    # For each c, compute the sum
    for c in range(p):
        real_sum = 0.0
        imag_sum = 0.0
        for n in range(1, N + 1):
            val = (L_vals[n-1] - c * n) % p
            angle = 2 * math.pi * val / p
            real_sum += math.cos(angle)
            imag_sum += math.sin(angle)
        magnitude = math.sqrt(real_sum * real_sum + imag_sum * imag_sum) / math.sqrt(N)
        if magnitude > max_sum:
            max_sum = magnitude
    return max_sum


def stouffer_pool(z_scores: List[float]) -> float:
    """Combine z-scores using Stouffer's method: Z = sum(z_i) / sqrt(k)."""
    k = len(z_scores)
    if k == 0:
        return 0.0
    return sum(z_scores) / math.sqrt(k)


def main():
    print("=" * 70)
    print("T-10579 Verification: p-adic Formal-Group Lift Residue")
    print("Formal-group p-adic lift residue pseudorandomness and Smart-slope decorrelation")
    print("=" * 70)
    
    results = []
    
    for p in PRIMES:
        print(f"\n--- Processing p = {p} ---")
        
        # Find minimal b
        try:
            b, r = find_minimal_b(p, A)
        except ValueError as e:
            print(f"  ERROR: {e}")
            results.append({
                'p': p, 'b': None, 'r': None, 'success': False,
                'error': str(e)
            })
            continue
        
        print(f"  Curve: y^2 = x^3 + {A}x + {b} (mod {p})")
        print(f"  Order r = {r} (prime, non-anomalous: {r != p})")
        
        # Verify curve properties
        if (4 * A * A * A + 27 * b * b) % p == 0:
            print(f"  ERROR: Curve is singular!")
            results.append({
                'p': p, 'b': b, 'r': r, 'success': False,
                'error': 'Singular curve'
            })
            continue
        
        if r == p:
            print(f"  ERROR: Curve is anomalous (r = p)!")
            results.append({
                'p': p, 'b': b, 'r': r, 'success': False,
                'error': 'Anomalous curve'
            })
            continue
        
        # Find generator point P
        ec_fp = EllipticCurveFp(p, A, b)
        try:
            P = ec_fp.find_generator()
        except ValueError as e:
            print(f"  ERROR: {e}")
            results.append({
                'p': p, 'b': b, 'r': r, 'success': False,
                'error': str(e)
            })
            continue
        
        print(f"  Generator P = {P}")
        
        N = (r - 1) // 2
        print(f"  N = (r-1)/2 = {N}")
        
        # Compute all L values for n=1..r-1
        try:
            L_values = compute_all_L_values(p, A, b, r, P)
        except ValueError as e:
            print(f"  ERROR computing L values: {e}")
            results.append({
                'p': p, 'b': b, 'r': r, 'success': False,
                'error': str(e)
            })
            continue
        
        # Verify antisymmetry
        violations = verify_antisymmetry_full(L_values, r, p)
        print(f"  Antisymmetry violations: {violations}")
        
        # Compute statistics on n=1..N
        z_lin = compute_z_lin(L_values, N)
        z_lag1 = compute_z_lag1(L_values, N)
        M_Smart = compute_M_Smart(L_values, N, p)
        threshold = math.sqrt(math.log(p) + 12)
        
        print(f"  z_lin = {z_lin:.6f} (threshold: |z| ≤ 3.0)")
        print(f"  z_lag1 = {z_lag1:.6f} (threshold: |z| ≤ 3.0)")
        print(f"  M_Smart = {M_Smart:.6f} (threshold: ≤ sqrt(ln(p)+12) = {threshold:.6f})")
        
        results.append({
            'p': p, 'b': b, 'r': r, 'N': N, 'P': P,
            'z_lin': z_lin, 'z_lag1': z_lag1,
            'M_Smart': M_Smart, 'threshold': threshold,
            'violations': violations,
            'success': True
        })
    
    # Summary
    print("\n" + "=" * 70)
    print("SUMMARY")
    print("=" * 70)
    
    z_lin_list = []
    z_lag1_list = []
    all_passed = True
    
    for res in results:
        if not res['success']:
            print(f"p={res['p']}: FAILED - {res.get('error', 'unknown')}")
            all_passed = False
            continue
        
        p = res['p']
        z_lin = res['z_lin']
        z_lag1 = res['z_lag1']
        M_Smart = res['M_Smart']
        threshold = res['threshold']
        violations = res['violations']
        
        lin_ok = abs(z_lin) <= 3.0
        lag1_ok = abs(z_lag1) <= 3.0
        smart_ok = M_Smart <= threshold
        anti_ok = violations == 0
        
        status = "PASS" if (lin_ok and lag1_ok and smart_ok and anti_ok) else "FAIL"
        if status == "FAIL":
            all_passed = False
        
        print(f"p={p}: b={res['b']}, r={res['r']}, N={res['N']}")
        print(f"  z_lin={z_lin:.6f} ({'OK' if lin_ok else 'FAIL'}), "
              f"z_lag1={z_lag1:.6f} ({'OK' if lag1_ok else 'FAIL'}), "
              f"M_Smart={M_Smart:.6f} ≤ {threshold:.6f} ({'OK' if smart_ok else 'FAIL'}), "
              f"antisym={violations} violations ({'OK' if anti_ok else 'FAIL'})")
        print(f"  Overall: {status}")
        
        z_lin_list.append(z_lin)
        z_lag1_list.append(z_lag1)
    
    # Pooled Stouffer scores
    if z_lin_list:
        Z_lin = stouffer_pool(z_lin_list)
        Z_lag1 = stouffer_pool(z_lag1_list)
        print(f"\nPooled Stouffer scores (k={len(z_lin_list)} curves):")
        print(f"  Z_lin = {Z_lin:.6f} (threshold: |Z| ≤ 2.5)")
        print(f"  Z_lag1 = {Z_lag1:.6f} (threshold: |Z| ≤ 2.5)")
        
        pooled_lin_ok = abs(Z_lin) <= 2.5
        pooled_lag1_ok = abs(Z_lag1) <= 2.5
        print(f"  Z_lin: {'OK' if pooled_lin_ok else 'FAIL'}")
        print(f"  Z_lag1: {'OK' if pooled_lag1_ok else 'FAIL'}")
        
        if not (pooled_lin_ok and pooled_lag1_ok):
            all_passed = False
    
    print("\n" + "=" * 70)
    if all_passed:
        print("HYPOTHESIS SUPPORTED: All criteria satisfied.")
        outcome = "supports"
    else:
        print("HYPOTHESIS REFUTED: One or more criteria failed.")
        outcome = "refutes"
    print("=" * 70)
    
    return outcome, results


if __name__ == "__main__":
    outcome, results = main()
    sys.exit(0 if outcome == "supports" else 1)