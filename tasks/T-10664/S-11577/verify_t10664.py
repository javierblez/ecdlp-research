#!/usr/bin/env python3
"""
Verify T-10664: Gowers U^3-norm quadratic uniformity of low-x subsets on prime-order E(F_p)

For each p in {101, 131, 157, 191, 223, 251}:
1. Find minimal b_p >= 1 such that curve y^2 = x^3 + x + b_p has odd prime order r_p != p
2. Find generator P_p with minimal x_0, then minimal y_0
3. Define A_p = {k in {1, ..., r_p-1} : x([k]P_p) < floor(p/4)}
4. Verify A_p = -A_p (inversion symmetry)
5. Verify Gowers U^3 energy-Fourier identity within 1e-6
6. Verify Gowers-Cauchy-Schwarz monotonicity: ||1_A - alpha||_{U^2} <= ||1_A - alpha||_{U^3}
7. Compare T(A_p) against C=40 matched inversion-symmetric random subsets
8. Compute z_p and Z_pool
"""

import sys
import math
import random
import hashlib
import json
from typing import List, Tuple, Dict, Optional, Set
from dataclasses import dataclass
import cmath

# =============================================================================
# Elliptic Curve Arithmetic
# =============================================================================

@dataclass(frozen=True)
class ECPoint:
    x: Optional[int]
    y: Optional[int]
    # None, None represents point at infinity O

    @staticmethod
    def infinity() -> 'ECPoint':
        return ECPoint(None, None)

    def is_infinity(self) -> bool:
        return self.x is None and self.y is None

    def __neg__(self) -> 'ECPoint':
        if self.is_infinity():
            return self
        return ECPoint(self.x, (-self.y) % self.curve.p)

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, ECPoint):
            return False
        return self.x == other.x and self.y == other.y

    def __hash__(self) -> int:
        return hash((self.x, self.y))


class EllipticCurve:
    def __init__(self, p: int, a: int, b: int):
        self.p = p
        self.a = a % p
        self.b = b % p
        # Verify non-singular: 4a^3 + 27b^2 != 0 mod p
        disc = (4 * pow(self.a, 3, p) + 27 * pow(self.b, 2, p)) % p
        if disc == 0:
            raise ValueError(f"Singular curve: discriminant = 0 mod {p}")

    def is_on_curve(self, point: ECPoint) -> bool:
        if point.is_infinity():
            return True
        lhs = (point.y * point.y) % self.p
        rhs = (point.x * point.x * point.x + self.a * point.x + self.b) % self.p
        return lhs == rhs

    def add(self, P: ECPoint, Q: ECPoint) -> ECPoint:
        if P.is_infinity():
            return Q
        if Q.is_infinity():
            return P
        if P.x == Q.x and (P.y + Q.y) % self.p == 0:
            return ECPoint.infinity()

        if P.x == Q.x and P.y == Q.y:
            # Point doubling
            if P.y == 0:
                return ECPoint.infinity()
            inv = pow(2 * P.y, -1, self.p)
            lam = (3 * P.x * P.x + self.a) * inv % self.p
        else:
            inv = pow(Q.x - P.x, -1, self.p)
            lam = (Q.y - P.y) * inv % self.p

        x3 = (lam * lam - P.x - Q.x) % self.p
        y3 = (lam * (P.x - x3) - P.y) % self.p
        return ECPoint(x3, y3)

    def mul(self, k: int, P: ECPoint) -> ECPoint:
        """Scalar multiplication: k * P"""
        if k == 0 or P.is_infinity():
            return ECPoint.infinity()
        if k < 0:
            return self.mul(-k, -P)

        result = ECPoint.infinity()
        addend = P
        while k > 0:
            if k & 1:
                result = self.add(result, addend)
            addend = self.add(addend, addend)
            k >>= 1
        return result

    def order(self) -> int:
        """Count points on the curve using Schoof's algorithm (simplified for small p)"""
        count = 1  # Point at infinity
        for x in range(self.p):
            rhs = (x * x * x + self.a * x + self.b) % self.p
            # Count solutions to y^2 = rhs mod p
            if rhs == 0:
                count += 1
            else:
                # Legendre symbol
                ls = pow(rhs, (self.p - 1) // 2, self.p)
                if ls == 1:
                    count += 2
                # ls == p-1 means no solutions
        return count

    def find_generator(self) -> ECPoint:
        """Find generator with minimal x, then minimal y"""
        r = self.order()
        # Check all points in order of increasing x, then y
        for x in range(self.p):
            rhs = (x * x * x + self.a * x + self.b) % self.p
            if rhs == 0:
                P = ECPoint(x, 0)
                if self.mul(r, P).is_infinity():
                    # Check if it's a generator (order = r)
                    # For prime order r, any non-identity point is a generator
                    return P
            else:
                ls = pow(rhs, (self.p - 1) // 2, self.p)
                if ls == 1:
                    # Find square root
                    # Tonelli-Shanks for p % 4 == 3
                    if self.p % 4 == 3:
                        y = pow(rhs, (self.p + 1) // 4, self.p)
                        P = ECPoint(x, y)
                        if self.mul(r, P).is_infinity():
                            return P
                        # Also check the other root
                        P = ECPoint(x, (-y) % self.p)
                        if self.mul(r, P).is_infinity():
                            return P
                    else:
                        # General Tonelli-Shanks
                        y = self._sqrt_mod(rhs)
                        if y is not None:
                            P = ECPoint(x, y)
                            if self.mul(r, P).is_infinity():
                                return P
                            P = ECPoint(x, (-y) % self.p)
                            if self.mul(r, P).is_infinity():
                                return P
        raise ValueError("No generator found")

    def _sqrt_mod(self, n: int) -> Optional[int]:
        """Tonelli-Shanks algorithm for square root modulo prime"""
        if n == 0:
            return 0
        if self.p == 2:
            return n
        if pow(n, (self.p - 1) // 2, self.p) != 1:
            return None
        if self.p % 4 == 3:
            return pow(n, (self.p + 1) // 4, self.p)
        # Factor p-1 = Q * 2^S
        Q = self.p - 1
        S = 0
        while Q % 2 == 0:
            Q //= 2
            S += 1
        # Find a non-residue z
        z = 2
        while pow(z, (self.p - 1) // 2, self.p) != self.p - 1:
            z += 1
        M = S
        c = pow(z, Q, self.p)
        t = pow(n, Q, self.p)
        R = pow(n, (Q + 1) // 2, self.p)
        while t != 1:
            # Find smallest i such that t^(2^i) = 1
            i = 1
            t2i = (t * t) % self.p
            while i < M:
                if t2i == 1:
                    break
                t2i = (t2i * t2i) % self.p
                i += 1
            b = pow(c, 1 << (M - i - 1), self.p)
            M = i
            c = (b * b) % self.p
            t = (t * c) % self.p
            R = (R * b) % self.p
        return R


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0:
        return False
    # Miller-Rabin for small numbers
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]:
        if a >= n:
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


# =============================================================================
# Gowers U^3 Norm Computations
# =============================================================================

def indicator_function(A: Set[int], r: int) -> List[float]:
    """Return list f[x] = 1 if x in A else 0 for x in Z/rZ"""
    return [1.0 if i in A else 0.0 for i in range(r)]


def centered_function(A: Set[int], r: int) -> List[float]:
    """Return f[x] = 1_A(x) - alpha where alpha = |A|/r"""
    alpha = len(A) / r
    return [(1.0 if i in A else 0.0) - alpha for i in range(r)]


def fft(signal: List[complex]) -> List[complex]:
    """Fast Fourier Transform (Cooley-Tukey)"""
    n = len(signal)
    if n == 1:
        return signal
    # Check if n is power of 2
    if n & (n - 1) == 0:
        # Standard FFT for power of 2
        even = fft(signal[0::2])
        odd = fft(signal[1::2])
        result = [0] * n
        for k in range(n // 2):
            t = cmath.exp(-2j * cmath.pi * k / n) * odd[k]
            result[k] = even[k] + t
            result[k + n // 2] = even[k] - t
        return result
    else:
        # DFT for arbitrary n (naive O(n^2) - fine for small r <= 251)
        result = []
        for k in range(n):
            s = 0
            for j in range(n):
                s += signal[j] * cmath.exp(-2j * cmath.pi * j * k / n)
            result.append(s)
        return result


def additive_energy(B: Set[int], r: int) -> int:
    """E(B) = |{(b1,b2,b3,b4) in B^4 : b1+b2 = b3+b4 mod r}|"""
    # Use convolution via FFT for efficiency
    f = indicator_function(B, r)
    # E(B) = sum_x (f * f)(x)^2 where * is convolution
    # (f * f)(x) = sum_y f(y) f(x-y)
    conv = [0] * r
    for x in range(r):
        s = 0
        for y in range(r):
            s += f[y] * f[(x - y) % r]
        conv[x] = s
    return int(round(sum(c * c for c in conv)))


def gowers_u3_norm_cubed(A: Set[int], r: int) -> float:
    """Compute ||1_A||_{U^3}^8 * r^4 = sum_h E(A ∩ (A - h))"""
    total = 0
    for h in range(r):
        # A ∩ (A - h) = {x : x in A and x+h in A}
        A_h = {x for x in A if (x + h) % r in A}
        total += additive_energy(A_h, r)
    return total


def gowers_u3_norm_cubed_fourier(A: Set[int], r: int) -> float:
    """Compute r^{-1} sum_{h,xi} |hat{1_{A ∩ (A-h)}}(xi)|^4"""
    total = 0.0
    for h in range(r):
        A_h = {x for x in A if (x + h) % r in A}
        f = indicator_function(A_h, r)
        # DFT
        f_hat = fft([complex(x, 0) for x in f])
        for xi in range(r):
            total += abs(f_hat[xi]) ** 4
    return total / r


def centered_gowers_u3_norm(A: Set[int], r: int) -> float:
    """Compute ||1_A - alpha||_{U^3}^8 = r^{-5} sum_{h,xi} |hat{Delta_h(1_A - alpha)}(xi)|^4"""
    f = centered_function(A, r)
    total = 0.0
    for h in range(r):
        # Delta_h f(x) = f(x) f(x+h)
        delta = [f[x] * f[(x + h) % r] for x in range(r)]
        delta_hat = fft([complex(x, 0) for x in delta])
        for xi in range(r):
            total += abs(delta_hat[xi]) ** 4
    return total / (r ** 5)


def centered_gowers_u2_norm(A: Set[int], r: int) -> float:
    """Compute ||1_A - alpha||_{U^2}^4 = r^{-4} sum_{xi} |hat{f}(xi)|^4 where f = 1_A - alpha
    
    With unnormalized DFT: hat{f}(xi) = sum_x f(x) e^{-2pi i xi x / r}
    The correct normalization is r^{-4} sum |hat{f}|^4 (not r^{-3}).
    """
    f = centered_function(A, r)
    f_hat = fft([complex(x, 0) for x in f])
    total = sum(abs(f_hat[xi]) ** 4 for xi in range(r))
    return total / (r ** 4)


def generate_matched_random_subset(A: Set[int], r: int, seed: int) -> Set[int]:
    """Generate inversion-symmetric random subset R of same size as A.
    R = -R, |R| = |A|, drawn uniformly from unordered pairs {k, r-k}."""
    # Pairs are {k, r-k} for k=1..(r-1)/2
    pairs = []
    for k in range(1, (r + 1) // 2):
        pairs.append((k, r - k))
    if r % 2 == 1:
        # When r is odd, k = r/2 is not an integer, so all pairs are distinct
        pass
    # Need to pick |A|/2 pairs (since |A| is even due to inversion symmetry)
    # Actually |A| could be odd if 0 in A, but 0 is not in A (A subset of {1..r-1})
    # So |A| is even
    rng = random.Random(seed)
    selected_pairs = rng.sample(pairs, len(A) // 2)
    R = set()
    for a, b in selected_pairs:
        R.add(a)
        R.add(b)
    return R


def compute_statistics(A: Set[int], r: int, C: int = 40, base_seed: int = 10664) -> Dict:
    """Compute T(A), and z-scores against C matched random subsets"""
    T_A = centered_gowers_u3_norm(A, r)
    
    T_random = []
    for i in range(C):
        seed = base_seed + i
        R = generate_matched_random_subset(A, r, seed)
        T_R = centered_gowers_u3_norm(R, r)
        T_random.append(T_R)
    
    mu = sum(T_random) / C
    # Sample standard deviation with Bessel's correction (ddof=1)
    if C > 1:
        sigma = math.sqrt(sum((x - mu) ** 2 for x in T_random) / (C - 1))
    else:
        sigma = 0.0
    
    z = (T_A - mu) / sigma if sigma > 0 else 0.0
    
    return {
        'T_A': T_A,
        'mu': mu,
        'sigma': sigma,
        'z': z,
        'T_random': T_random
    }


# =============================================================================
# Main Verification
# =============================================================================

def main():
    primes = [101, 131, 157, 191, 223, 251]
    results = []
    
    print("=" * 80)
    print("T-10664 Verification: Gowers U^3-norm quadratic uniformity")
    print("=" * 80)
    
    for p in primes:
        print(f"\n{'='*80}")
        print(f"Processing p = {p}")
        print(f"{'='*80}")
        
        # Find minimal b_p
        b_p = None
        r_p = None
        curve = None
        for b in range(1, p):
            # Check non-singular: 4 + 27b^2 != 0 mod p
            disc = (4 + 27 * b * b) % p
            if disc == 0:
                continue
            try:
                ec = EllipticCurve(p, 1, b)
                r = ec.order()
                if is_prime(r) and r != p and r % 2 == 1:
                    b_p = b
                    r_p = r
                    curve = ec
                    break
            except ValueError:
                continue
        
        if b_p is None:
            print(f"  ERROR: No suitable curve found for p={p}")
            continue
        
        print(f"  Curve: y^2 = x^3 + x + {b_p} (mod {p})")
        print(f"  Discriminant check: 4 + 27*{b_p}^2 = {(4 + 27*b_p*b_p) % p} != 0 mod {p} ✓")
        print(f"  Order r_p = {r_p} (prime: {is_prime(r_p)}, != p: {r_p != p}, odd: {r_p % 2 == 1}) ✓")
        
        # Find generator
        P = curve.find_generator()
        print(f"  Generator P = ({P.x}, {P.y})")
        
        # Verify P has order r_p
        assert curve.mul(r_p, P).is_infinity(), "Generator order mismatch"
        print(f"  Verified: [{r_p}]P = O ✓")
        
        # Build A_p
        threshold = p // 4  # floor(p/4)
        A_p = set()
        for k in range(1, r_p):
            kP = curve.mul(k, P)
            if kP.x is not None and kP.x < threshold:
                A_p.add(k)
        
        print(f"  Threshold floor(p/4) = {threshold}")
        print(f"  |A_p| = {len(A_p)}")
        print(f"  alpha_p = {len(A_p)} / {r_p} = {len(A_p)/r_p:.6f}")
        
        # Verify inversion symmetry: A_p = -A_p in Z/r_pZ
        # -k mod r_p = r_p - k
        neg_A = {(-k) % r_p for k in A_p}
        if 0 in neg_A:
            neg_A.remove(0)  # A_p is subset of {1..r_p-1}
        symmetric = (A_p == neg_A)
        print(f"  A_p = -A_p: {symmetric} ✓" if symmetric else f"  A_p = -A_p: {symmetric} ✗")
        assert symmetric, f"Inversion symmetry failed for p={p}"
        
        # Gowers U^3 energy-Fourier identity
        print(f"\n  Computing Gowers U^3 energy-Fourier identity...")
        energy_sum = gowers_u3_norm_cubed(A_p, r_p)
        fourier_sum = gowers_u3_norm_cubed_fourier(A_p, r_p)
        diff = abs(energy_sum - fourier_sum)
        print(f"    sum_h E(A ∩ (A-h)) = {energy_sum}")
        print(f"    r^-1 sum_h,xi |hat|^4 = {fourier_sum}")
        print(f"    Difference = {diff:.2e} {'✓' if diff < 1e-6 else '✗'}")
        assert diff < 1e-6, f"Energy-Fourier identity failed for p={p}: diff={diff}"
        
        # Gowers-Cauchy-Schwarz monotonicity: ||1_A - alpha||_{U^2} <= ||1_A - alpha||_{U^3}
        print(f"\n  Computing Gowers-Cauchy-Schwarz monotonicity...")
        u2_norm4 = centered_gowers_u2_norm(A_p, r_p)
        u3_norm8 = centered_gowers_u3_norm(A_p, r_p)
        u2_norm = u2_norm4 ** 0.25
        u3_norm = u3_norm8 ** 0.125
        print(f"    ||1_A - alpha||_U2^4 = {u2_norm4:.10f}")
        print(f"    ||1_A - alpha||_U3^8 = {u3_norm8:.10f}")
        print(f"    ||1_A - alpha||_U2 = {u2_norm:.10f}")
        print(f"    ||1_A - alpha||_U3 = {u3_norm:.10f}")
        print(f"    U2 <= U3: {u2_norm <= u3_norm + 1e-12} {'✓' if u2_norm <= u3_norm + 1e-12 else '✗'}")
        assert u2_norm <= u3_norm + 1e-12, f"Monotonicity failed for p={p}: U2={u2_norm}, U3={u3_norm}"
        
        # Statistical comparison with random subsets
        print(f"\n  Statistical comparison with C=40 matched random subsets...")
        stats = compute_statistics(A_p, r_p, C=40, base_seed=10664)
        print(f"    T(A_p) = {stats['T_A']:.10f}")
        print(f"    mu = {stats['mu']:.10f}")
        print(f"    sigma = {stats['sigma']:.10f}")
        print(f"    z_p = {stats['z']:.6f}")
        
        results.append({
            'p': p,
            'b_p': b_p,
            'r_p': r_p,
            'P_x': P.x,
            'P_y': P.y,
            'A_size': len(A_p),
            'alpha': len(A_p) / r_p,
            'energy_fourier_diff': diff,
            'u2_norm': u2_norm,
            'u3_norm': u3_norm,
            'monotonicity_ok': u2_norm <= u3_norm + 1e-12,
            'T_A': stats['T_A'],
            'mu': stats['mu'],
            'sigma': stats['sigma'],
            'z': stats['z']
        })
    
    # Summary
    print(f"\n{'='*80}")
    print("SUMMARY")
    print(f"{'='*80}")
    
    print(f"\n{'p':>5} {'b_p':>4} {'r_p':>6} {'P':>12} {'|A|':>5} {'alpha':>8} {'E-F diff':>10} {'U2':>10} {'U3':>10} {'U2<=U3':>6} {'T(A)':>12} {'z':>8}")
    for r in results:
        print(f"{r['p']:>5} {r['b_p']:>4} {r['r_p']:>6} ({r['P_x']},{r['P_y']}) {r['A_size']:>5} {r['alpha']:>8.6f} {r['energy_fourier_diff']:>10.2e} {r['u2_norm']:>10.6f} {r['u3_norm']:>10.6f} {'✓' if r['monotonicity_ok'] else '✗':>6} {r['T_A']:>12.6e} {r['z']:>8.4f}")
    
    # Compute pooled statistics
    z_values = [r['z'] for r in results]
    max_abs_z = max(abs(z) for z in z_values)
    Z_pool = sum(z_values) / math.sqrt(6)
    
    print(f"\nPer-curve z-scores: {[f'{z:.4f}' for z in z_values]}")
    print(f"max_p |z_p| = {max_abs_z:.4f} {'✓' if max_abs_z <= 3.0 else '✗'}")
    print(f"Z_pool = {Z_pool:.4f} {'✓' if abs(Z_pool) <= 2.5 else '✗'}")
    
    # Verdict
    all_identities_ok = all(r['energy_fourier_diff'] < 1e-6 and r['monotonicity_ok'] for r in results)
    stats_ok = max_abs_z <= 3.0 and abs(Z_pool) <= 2.5
    
    print(f"\nAll identities verified: {all_identities_ok}")
    print(f"Statistics within bounds: {stats_ok}")
    
    if all_identities_ok and stats_ok:
        verdict = "SUPPORTS"
    elif all_identities_ok and not stats_ok:
        verdict = "REFUTES"
    else:
        verdict = "INCONCLUSIVE"
    
    print(f"VERDICT: {verdict}")
    
    # Write report
    report = {
        'task': 'T-10664',
        'verdict': verdict,
        'curves': results,
        'max_abs_z': max_abs_z,
        'Z_pool': Z_pool,
        'all_identities_verified': all_identities_ok,
        'statistics_within_bounds': stats_ok
    }
    
    with open('/workspace/T-10664/REPORT.json', 'w') as f:
        json.dump(report, f, indent=2)
    
    # Also write markdown report
    with open('/workspace/T-10664/REPORT.md', 'w') as f:
        f.write("# T-10664 Verification Report\n\n")
        f.write(f"**Verdict: {verdict}**\n\n")
        f.write("## Curve Certification\n\n")
        f.write("| p | b_p | r_p | P | |A_p| | alpha |\n")
        f.write("|---|-----|-----|---|-----|-------|\n")
        for r in results:
            f.write(f"| {r['p']} | {r['b_p']} | {r['r_p']} | ({r['P_x']}, {r['P_y']}) | {r['A_size']} | {r['alpha']:.6f} |\n")
        
        f.write("\n## Identity Verification\n\n")
        f.write("| p | Energy-Fourier diff | U^2 norm | U^3 norm | U^2 <= U^3 |\n")
        f.write("|---|---------------------|----------|----------|------------|\n")
        for r in results:
            f.write(f"| {r['p']} | {r['energy_fourier_diff']:.2e} | {r['u2_norm']:.6f} | {r['u3_norm']:.6f} | {'✓' if r['monotonicity_ok'] else '✗'} |\n")
        
        f.write("\n## Statistical Comparison\n\n")
        f.write("| p | T(A_p) | mu | sigma | z_p |\n")
        f.write("|---|--------|----|-------|-----|\n")
        for r in results:
            f.write(f"| {r['p']} | {r['T_A']:.6e} | {r['mu']:.6e} | {r['sigma']:.6e} | {r['z']:.4f} |\n")
        
        f.write(f"\n**max_p |z_p| = {max_abs_z:.4f}** {'✓' if max_abs_z <= 3.0 else '✗'} (threshold: 3.0)\n")
        f.write(f"\n**Z_pool = {Z_pool:.4f}** {'✓' if abs(Z_pool) <= 2.5 else '✗'} (threshold: 2.5)\n")
        
        f.write(f"\n## Conclusion\n\n")
        f.write(f"- All exact identities verified: {all_identities_ok}\n")
        f.write(f"- Statistical bounds satisfied: {stats_ok}\n")
        f.write(f"- **Verdict: {verdict}**\n")
    
    print(f"\nReports written to REPORT.json and REPORT.md")
    return 0 if verdict != "INCONCLUSIVE" else 1


if __name__ == '__main__':
    sys.exit(main())