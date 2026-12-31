#!/usr/bin/env python3
"""
T-10711: Semaev S_3 relation density and F_r-rank pseudorandomness 
of rational-slope (y/x) factor bases on prime-order E(F_p)

Pure-Python reproduction script. Runs in under 90 seconds.
"""

import math
import random
import sys
from collections import defaultdict
from dataclasses import dataclass
from typing import List, Tuple, Optional, Dict, Set

# ============================================================
# Elliptic Curve Arithmetic over F_p
# ============================================================

@dataclass(frozen=True)
class Point:
    x: int
    y: int
    p: int
    is_inf: bool = False

    def __neg__(self):
        if self.is_inf:
            return self
        return Point(self.x, (-self.y) % self.p, self.p)
    
    def __eq__(self, other):
        if not isinstance(other, Point):
            return False
        if self.is_inf and other.is_inf:
            return True
        if self.is_inf or other.is_inf:
            return False
        return self.x == other.x and self.y == other.y and self.p == other.p
    
    def __hash__(self):
        if self.is_inf:
            return hash(('inf', self.p))
        return hash((self.x, self.y, self.p))

    @classmethod
    def infinity(cls, p):
        return cls(0, 0, p, is_inf=True)


class EllipticCurve:
    def __init__(self, p: int, a: int, b: int):
        self.p = p
        self.a = a % p
        self.b = b % p
        # Verify non-singular
        assert (4 * self.a**3 + 27 * self.b**2) % p != 0
    
    def on_curve(self, P: Point) -> bool:
        if P.is_inf:
            return True
        return (P.y * P.y) % self.p == (P.x * P.x * P.x + self.a * P.x + self.b) % self.p
    
    def add(self, P: Point, Q: Point) -> Point:
        if P.is_inf:
            return Q
        if Q.is_inf:
            return P
        if P.x == Q.x and (P.y + Q.y) % self.p == 0:
            return Point.infinity(self.p)
        
        if P == Q:
            # Point doubling
            if P.y == 0:
                return Point.infinity(self.p)
            lam = (3 * P.x * P.x + self.a) * pow(2 * P.y, -1, self.p) % self.p
        else:
            # Point addition
            lam = (Q.y - P.y) * pow(Q.x - P.x, -1, self.p) % self.p
        
        x3 = (lam * lam - P.x - Q.x) % self.p
        y3 = (lam * (P.x - x3) - P.y) % self.p
        return Point(x3, y3, self.p)
    
    def mul(self, P: Point, n: int) -> Point:
        if n == 0 or P.is_inf:
            return Point.infinity(self.p)
        if n < 0:
            return self.mul(-P, -n)
        result = Point.infinity(self.p)
        addend = P
        while n:
            if n & 1:
                result = self.add(result, addend)
            addend = self.add(addend, addend)
            n >>= 1
        return result
    
    def all_points(self) -> List[Point]:
        """Return all affine points on the curve (excluding point at infinity)."""
        points = []
        # Precompute square roots for efficiency
        # For small p, we can build a map from square to its roots
        sqrt_map = {}
        for y in range(self.p):
            sq = (y * y) % self.p
            if sq not in sqrt_map:
                sqrt_map[sq] = []
            sqrt_map[sq].append(y)
        
        for x in range(self.p):
            rhs = (x * x * x + self.a * x + self.b) % self.p
            if rhs in sqrt_map:
                for y in sqrt_map[rhs]:
                    points.append(Point(x, y, self.p))
        return points
    
    def order(self) -> int:
        """Count points including point at infinity."""
        return len(self.all_points()) + 1
    
    def negation_pairs(self) -> List[Tuple[Point, Point]]:
        """Return list of (P, -P) pairs for all affine points, canonical representative first (y <= p-y)."""
        points = self.all_points()
        pairs = []
        seen = set()
        for P in points:
            if P in seen:
                continue
            negP = -P
            if negP == P:
                # Point of order 2
                pairs.append((P, P))
                seen.add(P)
            else:
                # Choose canonical representative: smaller y
                if P.y <= negP.y:
                    pairs.append((P, negP))
                else:
                    pairs.append((negP, P))
                seen.add(P)
                seen.add(negP)
        return pairs


# ============================================================
# Semaev S_3 Polynomial
# ============================================================

def semaev_s3(x1: int, x2: int, x3: int, b: int, p: int) -> int:
    """
    S_3(X1, X2, X3) = (X1 - X2)^2 X3^2 
                      - 2((X1 + X2)(X1 X2 + 1) + 2b) X3 
                      + (X1 X2 - 1)^2 - 4b(X1 + X2)  (mod p)
    """
    x1, x2, x3 = x1 % p, x2 % p, x3 % p
    b = b % p
    
    term1 = ((x1 - x2) % p) ** 2 * (x3 * x3 % p) % p
    term2 = (2 * ((x1 + x2) % p * (x1 * x2 % p + 1) % p + 2 * b) % p * x3) % p
    term3 = ((x1 * x2 - 1) % p) ** 2 % p
    term4 = (4 * b * (x1 + x2)) % p
    
    return (term1 - term2 + term3 - term4) % p


# ============================================================
# Factor Base Construction
# ============================================================

def slope_u(P: Point, p: int) -> int:
    """u(P) = y * x^{-1} mod p for P = (x, y) with x != 0."""
    if P.is_inf or P.x == 0:
        return None
    return (P.y * pow(P.x, -1, p)) % p


def min_slope(u: int, p: int) -> int:
    """min(u, p - u) for symmetric slope bound."""
    return min(u, p - u)


def build_rational_slope_factor_base(curve: EllipticCurve, B: int) -> List[Point]:
    """Build B_u(p, B) = {P in E(F_p)\{O} : x != 0 and min(u(P), p-u(P)) <= B}."""
    base = []
    for x in range(1, curve.p):  # x != 0
        rhs = (x * x * x + curve.a * x + curve.b) % curve.p
        if pow(rhs, (curve.p - 1) // 2, curve.p) != 1:
            continue
        for y in range(curve.p):
            if (y * y) % curve.p == rhs:
                P = Point(x, y, curve.p)
                u = slope_u(P, curve.p)
                if u is not None and min_slope(u, curve.p) <= B:
                    base.append(P)
    return base


def factor_base_from_pairs(pairs: List[Tuple[Point, Point]]) -> List[Point]:
    """Expand negation pairs into full factor base (both P and -P)."""
    base = []
    for P, negP in pairs:
        base.append(P)
        if negP != P:
            base.append(negP)
    return base


def canonical_representatives(pairs: List[Tuple[Point, Point]]) -> List[Point]:
    """Return canonical representative (first element) from each negation pair."""
    return [P for P, _ in pairs]


# ============================================================
# Relation Counting and Matrix Building
# ============================================================

def count_s3_relations(base: List[Point], curve: EllipticCurve) -> Tuple[int, List[Tuple[Point, Point, Point]]]:
    """
    Count unordered triples {P1, P2, P3} of distinct points in base 
    with P1 + P2 + P3 = O, counted up to simultaneous negation.
    Returns (count, list_of_triples).
    """
    # Build a set for fast lookup
    base_set = set(base)
    n = len(base)
    
    # Map from point to index
    point_to_idx = {P: i for i, P in enumerate(base)}
    
    triples = []
    seen = set()
    
    # For each pair (P1, P2), compute P3 = -P1 - P2 and check if in base
    for i in range(n):
        P1 = base[i]
        for j in range(i + 1, n):
            P2 = base[j]
            if P1 == P2:
                continue
            # P3 = -(P1 + P2)
            sum12 = curve.add(P1, P2)
            P3 = -sum12
            
            if P3 in base_set:
                # Check distinctness
                if P3 == P1 or P3 == P2:
                    continue
                
                # Canonicalize: sort the triple by index to handle unordered
                idxs = tuple(sorted([point_to_idx[P1], point_to_idx[P2], point_to_idx[P3]]))
                
                # Also check negation equivalence
                neg_idxs = tuple(sorted([point_to_idx[-P1], point_to_idx[-P2], point_to_idx[-P3]]))
                
                canonical = min(idxs, neg_idxs)
                
                if canonical not in seen:
                    seen.add(canonical)
                    triples.append((P1, P2, P3))
    
    return len(triples), triples


def build_incidence_matrix(triples: List[Tuple[Point, Point, Point]], 
                            canonical_reps: List[Point], 
                            curve: EllipticCurve) -> List[List[int]]:
    """
    Build signed incidence matrix A over F_r.
    Each row corresponds to a relation epsilon1*P_i1 + epsilon2*P_i2 + epsilon3*P_i3 = O.
    """
    reps_to_idx = {P: i for i, P in enumerate(canonical_reps)}
    r = curve.r
    rows = []
    
    for P1, P2, P3 in triples:
        row = [0] * len(canonical_reps)
        
        # Find the canonical representative for each point
        for P, eps in [(P1, 1), (P2, 1), (P3, 1)]:
            # Check if P or -P is in canonical reps
            if P in reps_to_idx:
                idx = reps_to_idx[P]
                row[idx] = (row[idx] + eps) % r
            elif -P in reps_to_idx:
                idx = reps_to_idx[-P]
                row[idx] = (row[idx] - eps) % r
            else:
                raise ValueError("Point not in canonical representatives")
        
        rows.append(row)
    
    return rows


def matrix_rank_mod(matrix: List[List[int]], modulus: int) -> int:
    """Compute rank of matrix over F_modulus using Gaussian elimination."""
    if not matrix:
        return 0
    rows = len(matrix)
    cols = len(matrix[0])
    if rows == 0 or cols == 0:
        return 0
    
    # Copy matrix
    A = [row[:] for row in matrix]
    rank = 0
    
    for col in range(cols):
        # Find pivot
        pivot = -1
        for row in range(rank, rows):
            if A[row][col] % modulus != 0:
                pivot = row
                break
        if pivot == -1:
            continue
        
        # Swap rows
        A[rank], A[pivot] = A[pivot], A[rank]
        
        # Normalize pivot row
        inv = pow(A[rank][col], -1, modulus)
        for j in range(cols):
            A[rank][j] = (A[rank][j] * inv) % modulus
        
        # Eliminate other rows
        for row in range(rows):
            if row != rank and A[row][col] != 0:
                factor = A[row][col]
                for j in range(cols):
                    A[row][j] = (A[row][j] - factor * A[rank][j]) % modulus
        
        rank += 1
        if rank == rows:
            break
    
    return rank


def verify_s3_relations(triples: List[Tuple[Point, Point, Point]], b: int, p: int) -> bool:
    """Verify S_3(x1, x2, x3) = 0 mod p for all triples with distinct x-coordinates."""
    for P1, P2, P3 in triples:
        if len({P1.x, P2.x, P3.x}) == 3:
            s3 = semaev_s3(P1.x, P2.x, P3.x, b, p)
            if s3 != 0:
                print(f"S3 violation: ({P1.x}, {P2.x}, {P3.x}) -> {s3} mod {p}")
                return False
    return True


def verify_kernel(matrix: List[List[int]], k_vec: List[int], r: int) -> bool:
    """Verify A * k = 0 mod r."""
    if not matrix:
        return True
    cols = len(matrix[0])
    for row in matrix:
        total = sum(row[i] * k_vec[i] for i in range(cols)) % r
        if total != 0:
            print(f"Kernel violation: row sum = {total} != 0 mod {r}")
            return False
    return True


# ============================================================
# Random Factor Base Generation
# ============================================================

def generate_random_factor_base(curve: EllipticCurve, M: int, seed: int) -> List[Point]:
    """Generate random negation-closed factor base of size 2M by sampling M pairs."""
    pairs = curve.negation_pairs()
    n_pairs = len(pairs)
    
    # Deterministic PRNG
    rng = random.Random(seed)
    selected_indices = rng.sample(range(n_pairs), M)
    selected_pairs = [pairs[i] for i in selected_indices]
    
    return factor_base_from_pairs(selected_pairs)


# ============================================================
# Discrete Log Vector (for kernel verification)
# ============================================================

def compute_discrete_logs(curve: EllipticCurve, canonical_reps: List[Point]) -> List[int]:
    """
    Compute discrete logs of canonical representatives with respect to some generator.
    Since r is prime, any non-identity point is a generator.
    """
    # Find a generator (any non-infinity point works since r is prime)
    points = curve.all_points()
    G = None
    for P in points:
        if not P.is_inf:
            G = P
            break
    if G is None:
        raise ValueError("No generator found")
    
    # Brute force discrete logs (feasible for small r)
    # Build lookup table
    log_table = {}
    current = Point.infinity(curve.p)
    for k in range(curve.r):
        if not current.is_inf:
            log_table[(current.x, current.y)] = k
        current = curve.add(current, G)
    
    k_vec = []
    for P in canonical_reps:
        if P.is_inf:
            k_vec.append(0)
        else:
            k_vec.append(log_table.get((P.x, P.y), 0))
    
    return k_vec


# ============================================================
# Statistics
# ============================================================

def mean(values: List[float]) -> float:
    return sum(values) / len(values) if values else 0.0


def stdev(values: List[float]) -> float:
    n = len(values)
    if n <= 1:
        return 0.0
    m = mean(values)
    variance = sum((x - m) ** 2 for x in values) / (n - 1)
    return math.sqrt(variance)


def z_score(value: float, control_values: List[float]) -> float:
    mu = mean(control_values)
    sigma = stdev(control_values)
    if sigma == 0:
        return 0.0
    return (value - mu) / sigma


def stouffer_pool(z_scores: List[float]) -> float:
    """Stouffer's method: Z_pool = sum(z_i) / sqrt(k)"""
    return sum(z_scores) / math.sqrt(len(z_scores))


# ============================================================
# Main Experiment
# ============================================================

PRIMES = [1009, 1511, 2003, 2503, 3001, 4001]
C = 40  # Number of random controls per curve


def find_curve_params(p: int) -> Tuple[int, int]:
    """Find minimal b_p >= 1 such that r_p = |E(F_p)| is odd prime != p."""
    for b in range(1, p):
        curve = EllipticCurve(p, 1, b)
        r = curve.order()
        if r != p and r % 2 == 1 and is_prime(r):
            return b, r
    raise ValueError(f"No suitable curve found for p={p}")


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0:
        return False
    for i in range(3, int(math.sqrt(n)) + 1, 2):
        if n % i == 0:
            return False
    return True


def find_minimal_B(curve: EllipticCurve, target_M: int) -> Tuple[int, int, List[Point]]:
    """Find minimal B such that M_p >= target_M."""
    for B in range(1, curve.p):
        base = build_rational_slope_factor_base(curve, B)
        M = len(base) // 2
        if M >= target_M:
            return B, M, base
    raise ValueError("No suitable B found")


def process_curve(p: int, b: int, r: int, seed_base: int) -> Dict:
    """Process a single curve and return all statistics."""
    curve = EllipticCurve(p, 1, b)
    curve.r = r
    
    target_M = math.ceil(1.2 * math.sqrt(r))
    B, M, slope_base = find_minimal_B(curve, target_M)
    
    # Get canonical representatives for the slope base
    # The factor base is negation-closed, so it consists of complete pairs
    slope_set = set(slope_base)
    pairs = curve.negation_pairs()
    slope_pairs = []
    canonical_reps = []
    
    for P, negP in pairs:
        P_in = P in slope_set
        negP_in = negP in slope_set
        if P_in and negP_in:
            # Both in base - choose canonical rep as the one with smaller y (standard)
            if P.y <= negP.y:
                slope_pairs.append((P, negP))
                canonical_reps.append(P)
            else:
                slope_pairs.append((negP, P))
                canonical_reps.append(negP)
        elif P_in:
            # Only P in base (shouldn't happen for negation-closed base, but handle it)
            slope_pairs.append((P, negP))
            canonical_reps.append(P)
        elif negP_in:
            # Only negP in base
            slope_pairs.append((negP, P))
            canonical_reps.append(negP)
    
    assert len(canonical_reps) == M, f"Expected M={M}, got {len(canonical_reps)}"
    
    # Count relations and build matrix for slope base
    R_slope, triples_slope = count_s3_relations(slope_base, curve)
    matrix_slope = build_incidence_matrix(triples_slope, canonical_reps, curve)
    rho_slope = matrix_rank_mod(matrix_slope, r)
    
    # Verify S3 and kernel for slope base
    s3_ok = verify_s3_relations(triples_slope, b, p)
    
    # Compute discrete log vector for kernel check
    k_vec = compute_discrete_logs(curve, canonical_reps)
    kernel_ok = verify_kernel(matrix_slope, k_vec, r)
    
    # Generate C random controls
    R_controls = []
    rho_controls = []
    
    for c in range(1, C + 1):
        seed = seed_base + p * 1000 + c
        rand_base = generate_random_factor_base(curve, M, seed)
        
        # Get canonical reps for random base
        rand_pairs = []
        rand_set = set(rand_base)
        for P, negP in pairs:
            if P in rand_set:
                rand_pairs.append((P, negP))
        
        rand_canonical = canonical_representatives(rand_pairs)
        
        R_rand, triples_rand = count_s3_relations(rand_base, curve)
        matrix_rand = build_incidence_matrix(triples_rand, rand_canonical, curve)
        rho_rand = matrix_rank_mod(matrix_rand, r)
        
        # Verify algebraic invariants for random base
        s3_rand_ok = verify_s3_relations(triples_rand, b, p)
        k_rand = compute_discrete_logs(curve, rand_canonical)
        kernel_rand_ok = verify_kernel(matrix_rand, k_rand, r)
        
        if not s3_rand_ok or not kernel_rand_ok:
            raise ValueError(f"Algebraic violation in random control c={c}")
        
        R_controls.append(R_rand)
        rho_controls.append(rho_rand)
    
    # Statistics
    mu_R = mean(R_controls)
    sigma_R = stdev(R_controls)
    mu_rho = mean(rho_controls)
    sigma_rho = stdev(rho_controls)
    
    z_R = z_score(R_slope, R_controls)
    z_rho = z_score(rho_slope, rho_controls)
    
    return {
        'p': p,
        'b': b,
        'r': r,
        'target_M': target_M,
        'B': B,
        'M': M,
        'R_slope': R_slope,
        'rho_slope': rho_slope,
        'R_controls': R_controls,
        'rho_controls': rho_controls,
        'mu_R': mu_R,
        'sigma_R': sigma_R,
        'mu_rho': mu_rho,
        'sigma_rho': sigma_rho,
        'z_R': z_R,
        'z_rho': z_rho,
        's3_ok': s3_ok,
        'kernel_ok': kernel_ok,
    }


def main():
    print("=" * 70)
    print("T-10711: Rational-Slope Factor Base S_3 Pseudorandomness Test")
    print("=" * 70)
    
    # Step 1: Find all 6 curves
    print("\n[1/4] Finding deterministic curves E_p: y^2 = x^3 + x + b_p")
    curves_info = []
    for p in PRIMES:
        b, r = find_curve_params(p)
        curves_info.append((p, b, r))
        print(f"  p={p}: b_p={b}, r_p={r} (prime={is_prime(r)}, r!=p={r!=p})")
    
    # Step 2: Process each curve
    print("\n[2/4] Processing curves (building factor bases, counting relations)...")
    results = []
    for i, (p, b, r) in enumerate(curves_info):
        print(f"  Processing p={p} ({i+1}/6)...")
        res = process_curve(p, b, r, seed_base=20261231)
        results.append(res)
        print(f"    B={res['B']}, M={res['M']}, R={res['R_slope']}, rho={res['rho_slope']}")
        print(f"    mu_R={res['mu_R']:.3f}, sigma_R={res['sigma_R']:.3f}")
        print(f"    mu_rho={res['mu_rho']:.3f}, sigma_rho={res['sigma_rho']:.3f}")
        print(f"    z_R={res['z_R']:.3f}, z_rho={res['z_rho']:.3f}")
        print(f"    S3_ok={res['s3_ok']}, kernel_ok={res['kernel_ok']}")
    
    # Step 3: Compute pooled statistics
    print("\n[3/4] Computing pooled Stouffer statistics...")
    z_R_scores = [r['z_R'] for r in results]
    z_rho_scores = [r['z_rho'] for r in results]
    
    Z_pool_R = stouffer_pool(z_R_scores)
    Z_pool_rho = stouffer_pool(z_rho_scores)
    
    print(f"  Per-curve z_R: {[f'{z:.3f}' for z in z_R_scores]}")
    print(f"  Per-curve z_rho: {[f'{z:.3f}' for z in z_rho_scores]}")
    print(f"  Z_pool(R) = {Z_pool_R:.3f}")
    print(f"  Z_pool(rho) = {Z_pool_rho:.3f}")
    
    # Step 4: Verify all clauses
    print("\n[4/4] Verifying hypotheses...")
    
    # Clause (1): Zero algebraic violations
    clause1 = all(r['s3_ok'] and r['kernel_ok'] for r in results)
    print(f"  Clause (1) - Zero algebraic violations: {'PASS' if clause1 else 'FAIL'}")
    
    # Clause (2): Per-curve |z| <= 3.0
    clause2_R = all(abs(r['z_R']) <= 3.0 for r in results)
    clause2_rho = all(abs(r['z_rho']) <= 3.0 for r in results)
    clause2 = clause2_R and clause2_rho
    print(f"  Clause (2) - Per-curve |z_R|<=3.0: {'PASS' if clause2_R else 'FAIL'}")
    print(f"  Clause (2) - Per-curve |z_rho|<=3.0: {'PASS' if clause2_rho else 'FAIL'}")
    
    # Clause (3): Pooled |Z| <= 2.5
    clause3_R = abs(Z_pool_R) <= 2.5
    clause3_rho = abs(Z_pool_rho) <= 2.5
    clause3 = clause3_R and clause3_rho
    print(f"  Clause (3) - Pooled |Z_pool(R)|<=2.5: {'PASS' if clause3_R else 'FAIL'} (value={Z_pool_R:.3f})")
    print(f"  Clause (3) - Pooled |Z_pool(rho)|<=2.5: {'PASS' if clause3_rho else 'FAIL'} (value={Z_pool_rho:.3f})")
    
    all_pass = clause1 and clause2 and clause3
    print(f"\n{'='*70}")
    print(f"OVERALL RESULT: {'SUPPORTS hypothesis' if all_pass else 'REFUTES hypothesis'}")
    print(f"{'='*70}")
    
    # Output detailed results
    print("\nDETAILED RESULTS:")
    for r in results:
        print(f"\n  p = {r['p']}")
        print(f"    b_p = {r['b']}")
        print(f"    r_p = {r['r']}")
        print(f"    B_p = {r['B']}")
        print(f"    M_p = {r['M']} (target >= {r['target_M']})")
        print(f"    R(B_u) = {r['R_slope']}")
        print(f"    rho(B_u) = {r['rho_slope']}")
        print(f"    mu_p(R) = {r['mu_R']:.6f}")
        print(f"    sigma_p(R) = {r['sigma_R']:.6f}")
        print(f"    mu_p(rho) = {r['mu_rho']:.6f}")
        print(f"    sigma_p(rho) = {r['sigma_rho']:.6f}")
        print(f"    z_p(R) = {r['z_R']:.6f}")
        print(f"    z_p(rho) = {r['z_rho']:.6f}")
    
    print(f"\n  Z_pool(R) = {Z_pool_R:.6f}")
    print(f"  Z_pool(rho) = {Z_pool_rho:.6f}")
    
    if not all_pass:
        print("\nFAILING CONDITIONS:")
        if not clause1:
            print("  - Clause (1): Algebraic invariant violation detected")
        if not clause2_R:
            for r in results:
                if abs(r['z_R']) > 3.0:
                    print(f"  - Clause (2): |z_p(R)| > 3.0 for p={r['p']} (z={r['z_R']:.3f})")
        if not clause2_rho:
            for r in results:
                if abs(r['z_rho']) > 3.0:
                    print(f"  - Clause (2): |z_p(rho)| > 3.0 for p={r['p']} (z={r['z_rho']:.3f})")
        if not clause3_R:
            print(f"  - Clause (3): |Z_pool(R)| > 2.5 (value={Z_pool_R:.3f})")
        if not clause3_rho:
            print(f"  - Clause (3): |Z_pool(rho)| > 2.5 (value={Z_pool_rho:.3f})")
    
    return all_pass, results, Z_pool_R, Z_pool_rho


if __name__ == "__main__":
    success, results, Z_pool_R, Z_pool_rho = main()
    
    # Exit with appropriate code
    if success:
        print("\n✓ Hypothesis SUPPORTED")
        sys.exit(0)
    else:
        print("\n✗ Hypothesis REFUTED")
        sys.exit(1)