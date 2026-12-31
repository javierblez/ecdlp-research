#!/usr/bin/env python3
"""
Verify T-10582: Cayley-graph spectral radius and fourth-moment energy
pseudorandomness of low-x generating sets on prime-order E(F_p).

Pure Python implementation, no external dependencies.
"""

import math
import random
import sys
from typing import List, Tuple, Optional

# ─── Elliptic Curve Operations ───

def mod_inv(a: int, p: int) -> int:
    """Modular inverse using extended Euclidean algorithm."""
    return pow(a, -1, p)

class EllipticCurve:
    def __init__(self, a: int, b: int, p: int):
        self.a = a % p
        self.b = b % p
        self.p = p
        # Check non-singular
        assert (4 * self.a**3 + 27 * self.b**2) % p != 0, "Singular curve"

    def is_on_curve(self, x: int, y: int) -> bool:
        """Check if (x, y) satisfies y^2 = x^3 + ax + b (mod p)."""
        return (y * y - (x * x * x + self.a * x + self.b)) % self.p == 0

    def point_add(self, P: Optional[Tuple[int, int]], Q: Optional[Tuple[int, int]]) -> Optional[Tuple[int, int]]:
        """Add two points on the curve. None represents point at infinity O."""
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2 and (y1 + y2) % self.p == 0:
            return None  # P + (-P) = O
        if P == Q:
            # Point doubling
            if y1 == 0:
                return None
            lam = (3 * x1 * x1 + self.a) * mod_inv(2 * y1, self.p) % self.p
        else:
            # Point addition
            lam = (y2 - y1) * mod_inv(x2 - x1, self.p) % self.p
        x3 = (lam * lam - x1 - x2) % self.p
        y3 = (lam * (x1 - x3) - y1) % self.p
        return (x3, y3)

    def scalar_mul(self, n: int, P: Tuple[int, int]) -> Optional[Tuple[int, int]]:
        """Compute n * P using double-and-add."""
        if n == 0:
            return None
        if n < 0:
            return self.scalar_mul(-n, (P[0], (-P[1]) % self.p))
        result = None
        addend = P
        while n > 0:
            if n & 1:
                result = self.point_add(result, addend)
            addend = self.point_add(addend, addend)
            n >>= 1
        return result

    def count_points(self) -> int:
        """Count points on E(F_p) including point at infinity. Brute force for small p."""
        count = 1  # Point at infinity
        for x in range(self.p):
            rhs = (x * x * x + self.a * x + self.b) % self.p
            # Count solutions to y^2 = rhs
            # Use Legendre symbol
            if rhs == 0:
                count += 1
            else:
                ls = pow(rhs, (self.p - 1) // 2, self.p)
                if ls == 1:
                    count += 2
        return count

    def find_generator(self) -> Tuple[int, int]:
        """Find generator with minimal x, then minimal y."""
        r = self.count_points()
        # Group is cyclic of prime order r, so any non-identity point is generator
        for x in range(self.p):
            for y in range(self.p):
                if self.is_on_curve(x, y):
                    return (x, y)
        raise ValueError("No affine points found")

    def get_all_points(self) -> List[Tuple[int, int]]:
        """Get all affine points on the curve."""
        points = []
        for x in range(self.p):
            for y in range(self.p):
                if self.is_on_curve(x, y):
                    points.append((x, y))
        return points

    def discrete_log(self, P: Tuple[int, int], Q: Tuple[int, int], r: int) -> int:
        """Compute discrete log: find n such that n*P = Q (mod r).
        Since r is prime and small, use baby-step giant-step."""
        if Q is None:
            return 0
        if P == Q:
            return 1
        m = int(math.isqrt(r)) + 1
        # Baby steps: store j*P for j = 0, 1, ..., m-1
        table = {}
        current = None  # 0*P = O
        for j in range(m):
            table[current] = j
            current = self.point_add(current, P)
        # Giant steps: factor = -m*P, check Q + i*factor
        factor = self.scalar_mul(-m, P)
        current = Q
        for i in range(m + 1):
            if current in table:
                return (i * m + table[current]) % r
            current = self.point_add(current, factor)
        raise ValueError("Discrete log not found")


# ─── Spectral Computation ───

def compute_eigenvalues(n_list: List[int], r: int) -> List[float]:
    """Compute λ_t = 2 * sum_{j=1}^k cos(2π t n_j / r) for t=0..r-1."""
    lambdas = []
    for t in range(r):
        s = 0.0
        for n in n_list:
            s += math.cos(2 * math.pi * t * n / r)
        lambdas.append(2.0 * s)
    return lambdas


def verify_identities(lambdas: List[float], n_list: List[int], r: int, k: int) -> dict:
    """Verify all exact spectral identities within 1e-6."""
    errors = {}
    
    # λ_0 = 2k
    lambda_0 = lambdas[0]
    errors['lambda_0'] = abs(lambda_0 - 2 * k)
    
    # Symmetry: λ_{r-t} = λ_t for t=1..r-1
    max_sym_err = 0.0
    for t in range(1, r):
        err = abs(lambdas[r - t] - lambdas[t])
        if err > max_sym_err:
            max_sym_err = err
    errors['symmetry'] = max_sym_err
    
    # Second moment: (1/r) * sum λ_t^2 = 2k
    second_moment = sum(l * l for l in lambdas) / r
    errors['second_moment'] = abs(second_moment - 2 * k)
    
    # Fourth moment: (1/r) * sum λ_t^4 = E(S_k) (additive energy)
    # E(S_k) = |{(u1,u2,u3,u4) in S_k^4 : u1+u2 = u3+u4}|
    # For S_k with elements ±n_j, this equals number of solutions to ±n_a ± n_b = ±n_c ± n_d
    # We can compute it directly from n_list
    fourth_moment = sum(l**4 for l in lambdas) / r
    
    # Compute exact additive energy E(S_k)
    # S_k = {±n_1, ..., ±n_k} as subset of Z/rZ
    S = set()
    for n in n_list:
        S.add(n % r)
        S.add((-n) % r)
    S_list = list(S)
    assert len(S_list) == 2 * k
    
    # Count solutions to a + b = c + d
    E = 0
    # Use dictionary for pair sums
    pair_sums = {}
    for a in S_list:
        for b in S_list:
            s = (a + b) % r
            pair_sums[s] = pair_sums.get(s, 0) + 1
    for count in pair_sums.values():
        E += count * count
    
    errors['fourth_moment'] = abs(fourth_moment - E)
    errors['E_Sk'] = E
    
    return errors


def spectral_radius(lambdas: List[float], r: int) -> float:
    """Compute λ(S_k) = max_{1≤t≤r-1} |λ_t|."""
    return max(abs(lambdas[t]) for t in range(1, r))


def lower_bound(r: int, k: int) -> float:
    """Compute sqrt(2k(r-2k)/(r-1))."""
    return math.sqrt(2 * k * (r - 2 * k) / (r - 1))


# ─── Random Controls ───

def random_generating_set(k: int, r: int, seed: int) -> List[int]:
    """Generate random negation-symmetric set of size 2k.
    Sample k distinct integers from {1, ..., (r-1)/2} without replacement."""
    rng = random.Random(seed)
    half = (r - 1) // 2
    chosen = rng.sample(range(1, half + 1), k)
    return chosen


def main():
    primes = [503, 601, 701, 809, 907, 1009]
    a = 1
    C = 60
    base_seed = 20261231
    
    all_results = []
    all_passed = True
    
    print("=" * 70)
    print("T-10582 Verification")
    print("=" * 70)
    
    for p in primes:
        print(f"\n--- Curve p = {p} ---")
        
        # Find minimal b >= 1 such that curve is non-singular and |E| is prime != p
        b = 1
        while True:
            if (4 * a**3 + 27 * b**2) % p == 0:
                b += 1
                continue
            curve = EllipticCurve(a, b, p)
            r = curve.count_points()
            # Check if r is prime and r != p
            if r != p and all(r % d != 0 for d in range(2, int(math.isqrt(r)) + 1)):
                break
            b += 1
        
        print(f"  a={a}, b={b}, r={r} (prime)")
        
        # Find generator P with minimal x, then minimal y
        P = curve.find_generator()
        print(f"  Generator P = {P}")
        
        # Verify P has order r
        assert curve.scalar_mul(r, P) is None, "Generator order != r"
        print(f"  Verified: r*P = O")
        
        # k = floor(sqrt(r)/2)
        k = int(math.isqrt(r)) // 2
        print(f"  k = floor(sqrt({r})/2) = {k}")
        
        # Find S_k: k smallest x-coordinates with affine points, take both y and -y
        # Get all points grouped by x
        points_by_x = {}
        for x in range(p):
            for y in range(p):
                if curve.is_on_curve(x, y):
                    if x not in points_by_x:
                        points_by_x[x] = []
                    points_by_x[x].append(y)
        
        # Sort x values, take first k
        sorted_x = sorted(points_by_x.keys())
        assert len(sorted_x) >= k, f"Not enough x-coordinates: {len(sorted_x)} < {k}"
        chosen_x = sorted_x[:k]
        
        print(f"  Chosen x-coordinates: {chosen_x}")
        
        # Get discrete logs for the k pairs
        n_list = []
        for x in chosen_x:
            ys = points_by_x[x]
            # Take the point with minimal y
            y = min(ys)
            Q = (x, y)
            n = curve.discrete_log(P, Q, r)
            # Ensure n in {1, ..., (r-1)/2}
            if n > (r - 1) // 2:
                n = r - n
            n_list.append(n)
        
        print(f"  Discrete logs n_j: {n_list}")
        print(f"  All n_j in [1, {(r-1)//2}]: {all(1 <= n <= (r-1)//2 for n in n_list)}")
        print(f"  All n_j distinct: {len(set(n_list)) == k}")
        
        # Compute eigenvalues
        lambdas = compute_eigenvalues(n_list, r)
        
        # Verify identities
        errors = verify_identities(lambdas, n_list, r, k)
        print(f"  λ_0 error: {errors['lambda_0']:.2e}")
        print(f"  Symmetry error: {errors['symmetry']:.2e}")
        print(f"  Second moment error: {errors['second_moment']:.2e}")
        print(f"  Fourth moment error: {errors['fourth_moment']:.2e}")
        print(f"  E(S_k) = {errors['E_Sk']}")
        
        # Check all within 1e-6
        tol = 1e-6
        identity_checks = [
            errors['lambda_0'] < tol,
            errors['symmetry'] < tol,
            errors['second_moment'] < tol,
            errors['fourth_moment'] < tol,
        ]
        all_identities_pass = all(identity_checks)
        print(f"  All identities pass (1e-6): {all_identities_pass}")
        if not all_identities_pass:
            all_passed = False
        
        # Spectral radius and bounds
        lambda_Sk = spectral_radius(lambdas, r)
        lb = lower_bound(r, k)
        upper_bound = 2 * k
        bounds_check = lb < lambda_Sk < upper_bound
        print(f"  λ(S_k) = {lambda_Sk:.6f}")
        print(f"  Lower bound sqrt(2k(r-2k)/(r-1)) = {lb:.6f}")
        print(f"  Upper bound 2k = {upper_bound}")
        print(f"  Bounds check: {bounds_check}")
        if not bounds_check:
            all_passed = False
        
        # Random controls
        print(f"  Generating {C} random controls...")
        random_lambdas = []
        for i in range(C):
            seed = base_seed + p + i
            n_rand = random_generating_set(k, r, seed)
            lambdas_rand = compute_eigenvalues(n_rand, r)
            lambda_rand = spectral_radius(lambdas_rand, r)
            random_lambdas.append(lambda_rand)
        
        mu_p = sum(random_lambdas) / C
        # Population std (ddof=0) as per prior tasks
        sigma_p = math.sqrt(sum((x - mu_p)**2 for x in random_lambdas) / C)
        
        z_p = (lambda_Sk - mu_p) / sigma_p if sigma_p > 0 else 0.0
        
        print(f"  μ_p = {mu_p:.6f}, σ_p = {sigma_p:.6f}")
        print(f"  z_p = {z_p:.6f}")
        
        all_results.append({
            'p': p, 'b': b, 'r': r, 'k': k,
            'n_list': n_list,
            'lambda_Sk': lambda_Sk,
            'mu_p': mu_p, 'sigma_p': sigma_p, 'z_p': z_p,
            'errors': errors,
            'bounds_check': bounds_check,
            'identities_pass': all_identities_pass
        })
    
    # Pooled Stouffer statistic
    Z_pool = sum(r['z_p'] for r in all_results) / math.sqrt(len(all_results))
    max_abs_z = max(abs(r['z_p']) for r in all_results)
    
    print("\n" + "=" * 70)
    print("SUMMARY")
    print("=" * 70)
    for r in all_results:
        print(f"p={r['p']:4d}: r={r['r']:5d}, k={r['k']:2d}, λ={r['lambda_Sk']:.6f}, z={r['z_p']:+.6f}, bounds={r['bounds_check']}, identities={r['identities_pass']}")
    
    print(f"\nmax |z_p| = {max_abs_z:.6f} (threshold: 3.0)")
    print(f"Z_pool = {Z_pool:.6f} (threshold: 2.5)")
    
    hypothesis_supports = (max_abs_z <= 3.0) and (abs(Z_pool) <= 2.5)
    print(f"\nHypothesis: {'SUPPORTS' if hypothesis_supports else 'REFUTES'}")
    print(f"All checks passed: {all_passed and hypothesis_supports}")
    
    # Prepare report
    report = f"""# T-10582 Verification Report

## Curves Certified
"""
    for r in all_results:
        report += f"- p={r['p']}, a=1, b={r['b']}, r={r['r']} (prime), k={r['k']}, P=generator with minimal x\n"
        report += f"  n_j = {r['n_list']}\n"
    
    report += f"""
## Exact Spectral Identities (all within 1e-6)
"""
    for r in all_results:
        e = r['errors']
        report += f"- p={r['p']}: λ_0 err={e['lambda_0']:.2e}, symmetry err={e['symmetry']:.2e}, 2nd moment err={e['second_moment']:.2e}, 4th moment err={e['fourth_moment']:.2e}, E(S_k)={e['E_Sk']}\n"
    
    report += f"""
## Spectral Radius Bounds
"""
    for r in all_results:
        lb = lower_bound(r['r'], r['k'])
        report += f"- p={r['p']}: sqrt(2k(r-2k)/(r-1))={lb:.6f} < λ(S_k)={r['lambda_Sk']:.6f} < 2k={2*r['k']}: {r['bounds_check']}\n"
    
    report += f"""
## Random Controls (C=60, seed=20261231+p+i)
"""
    for r in all_results:
        report += f"- p={r['p']}: μ_p={r['mu_p']:.6f}, σ_p={r['sigma_p']:.6f}, z_p={r['z_p']:+.6f}\n"
    
    report += f"""
## Pooled Stouffer Statistic
- max_p |z_p| = {max_abs_z:.6f} ≤ 3.0: {max_abs_z <= 3.0}
- Z_pool = {Z_pool:.6f} ≤ 2.5: {abs(Z_pool) <= 2.5}

## Verdict
**{ 'SUPPORTS' if hypothesis_supports else 'REFUTES' }**
"""
    
    with open('/workspace/T-10582/REPORT.md', 'w') as f:
        f.write(report)
    
    print("\nReport written to REPORT.md")
    
    return 0 if (all_passed and hypothesis_supports) else 1


if __name__ == '__main__':
    sys.exit(main())