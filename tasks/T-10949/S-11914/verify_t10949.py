#!/usr/bin/env python3
"""
T-10949: Internal 3-relation density and F_r-rank pseudorandomness
of interval-x and slope-pencil rational-map factor bases on prime-order E(F_p)

Exact S3 census and F_r-rank verification for:
- Interval-x factor base F_x (K smallest x-coordinates)
- Slope-pencil factor base F_{y/x} (K distinct nonzero x minimizing min((y/x) mod p, (-y/x) mod p))
vs 50 deterministic SHA-256-seeded random control factor bases per curve.

6 certified curves: (p, a, b, r, K) in
{(2003, 1, 20, 2083, 68),
 (4001, 1, 27, 4019, 95),
 (6007, 1, 38, 6073, 116),
 (8009, 1, 77, 7919, 133),
 (10007, 1, 28, 9851, 148),
 (15013, 1, 35, 15073, 184)}
"""

import hashlib
import math
import sys
from dataclasses import dataclass
from typing import List, Tuple, Set, Dict, Optional

# Curve parameters: (p, a, b, r, K)
CURVES = [
    (2003, 1, 20, 2083, 68),
    (4001, 1, 27, 4019, 95),
    (6007, 1, 38, 6073, 116),
    (8009, 1, 77, 7919, 133),
    (10007, 1, 28, 9851, 148),
    (15013, 1, 35, 15073, 184),
]

N_CONTROLS = 50
SEED_BASE = 20270101  # Base seed for deterministic SHA-256 seeding


@dataclass
class Point:
    x: int
    y: int
    is_inf: bool = False

    def __eq__(self, other):
        if self.is_inf and other.is_inf:
            return True
        if self.is_inf or other.is_inf:
            return False
        return self.x == other.x and self.y == other.y

    def __hash__(self):
        if self.is_inf:
            return hash('inf')
        return hash((self.x, self.y))

    def negate(self, p: int) -> 'Point':
        if self.is_inf:
            return Point(0, 0, True)
        return Point(self.x, (-self.y) % p)

    def __repr__(self):
        if self.is_inf:
            return "O"
        return f"({self.x}, {self.y})"


def mod_inv(a: int, p: int) -> int:
    """Modular inverse using extended Euclidean algorithm."""
    return pow(a, p - 2, p)


def point_add(P: Point, Q: Point, a: int, p: int) -> Point:
    """Elliptic curve point addition on y^2 = x^3 + ax + b."""
    if P.is_inf:
        return Q
    if Q.is_inf:
        return P
    if P.x == Q.x and (P.y + Q.y) % p == 0:
        return Point(0, 0, True)
    if P.x == Q.x and P.y == Q.y:
        # Point doubling
        lam = ((3 * P.x * P.x + a) * mod_inv(2 * P.y, p)) % p
    else:
        lam = ((Q.y - P.y) * mod_inv(Q.x - P.x, p)) % p
    x3 = (lam * lam - P.x - Q.x) % p
    y3 = (lam * (P.x - x3) - P.y) % p
    return Point(x3, y3)


def scalar_mul(k: int, P: Point, a: int, p: int) -> Point:
    """Scalar multiplication using double-and-add."""
    if k == 0 or P.is_inf:
        return Point(0, 0, True)
    if k < 0:
        return scalar_mul(-k, P.negate(p), a, p)
    R = Point(0, 0, True)
    Q = P
    while k > 0:
        if k & 1:
            R = point_add(R, Q, a, p)
        Q = point_add(Q, Q, a, p)
        k >>= 1
    return R


def is_on_curve(P: Point, a: int, b: int, p: int) -> bool:
    if P.is_inf:
        return True
    return (P.y * P.y) % p == (P.x * P.x * P.x + a * P.x + b) % p


def count_points_naive(a: int, b: int, p: int) -> int:
    """Count points on y^2 = x^3 + ax + b over F_p by brute force."""
    count = 1  # Point at infinity
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        # Count y such that y^2 = rhs
        if rhs == 0:
            count += 1
        else:
            # Legendre symbol
            ls = pow(rhs, (p - 1) // 2, p)
            if ls == 1:
                count += 2
    return count


def get_all_affine_points(a: int, b: int, p: int) -> List[Point]:
    """Get all affine points on the curve."""
    points = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            points.append(Point(x, 0))
        else:
            ls = pow(rhs, (p - 1) // 2, p)
            if ls == 1:
                # Find square roots using Tonelli-Shanks
                # For p % 4 == 3, sqrt = rhs^((p+1)/4)
                if p % 4 == 3:
                    y = pow(rhs, (p + 1) // 4, p)
                    points.append(Point(x, y))
                    points.append(Point(x, (-y) % p))
                else:
                    # General Tonelli-Shanks
                    y = tonelli_shanks(rhs, p)
                    if y is not None:
                        points.append(Point(x, y))
                        points.append(Point(x, (-y) % p))
    return points


def tonelli_shanks(n: int, p: int) -> Optional[int]:
    """Tonelli-Shanks algorithm for square root modulo prime p."""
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
    # Find z which is a quadratic non-residue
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
        t2 = (t * t) % p
        while i < M:
            if t2 == 1:
                break
            t2 = (t2 * t2) % p
            i += 1
        if i == M:
            return None
        b = pow(c, 1 << (M - i - 1), p)
        M = i
        c = (b * b) % p
        t = (t * c) % p
        R = (R * b) % p
    return R


def build_interval_x_factor_base(points: List[Point], K: int) -> List[Point]:
    """Build interval-x factor base: K points with smallest x-coordinates.
    Each x-coordinate contributes at most one point (we pick the one with smaller y)."""
    # Group by x, pick one representative per x (the one with smaller y)
    x_to_point = {}
    for P in points:
        if P.x not in x_to_point or P.y < x_to_point[P.x].y:
            x_to_point[P.x] = P
    # Sort by x-coordinate
    sorted_x = sorted(x_to_point.keys())
    # Take first K
    selected = [x_to_point[x] for x in sorted_x[:K]]
    return selected


def build_slope_pencil_factor_base(points: List[Point], K: int, p: int) -> List[Point]:
    """Build slope-pencil (y/x) factor base:
    K distinct nonzero x-coordinates minimizing min((y/x) mod p, (-y/x) mod p).
    For each x, we have two points ±P = (x, y) and (x, -y). The slopes are y/x and -y/x.
    We take min((y/x) mod p, (-y/x) mod p) as the 'pencil' value.
    We want the K x-coordinates with smallest pencil values."""
    # Group by x, get the point with y > 0 (or any, since pencil is same for ±P)
    x_to_pencil = {}
    x_to_point = {}
    for P in points:
        if P.x == 0:
            continue  # Skip x=0 (infinite slope)
        if P.x not in x_to_point:
            x_to_point[P.x] = P
        # For this x, compute pencil = min(y * inv(x) mod p, -y * inv(x) mod p)
        inv_x = mod_inv(P.x, p)
        slope = (P.y * inv_x) % p
        neg_slope = (-P.y * inv_x) % p
        pencil = min(slope, neg_slope)
        if P.x not in x_to_pencil or pencil < x_to_pencil[P.x]:
            x_to_pencil[P.x] = pencil
    # Sort by pencil value
    sorted_x = sorted(x_to_pencil.keys(), key=lambda x: x_to_pencil[x])
    # Take first K
    selected = [x_to_point[x] for x in sorted_x[:K]]
    return selected


def sha256_seed(base_seed: int, curve_idx: int, control_idx: int) -> int:
    """Generate deterministic seed using SHA-256."""
    data = f"{base_seed}:{curve_idx}:{control_idx}".encode()
    h = hashlib.sha256(data).digest()
    return int.from_bytes(h[:8], 'big')


def build_random_factor_base(points: List[Point], K: int, seed: int) -> List[Point]:
    """Build a random factor base of size K using deterministic seed."""
    # We need K distinct x-coordinates. Group points by x.
    x_to_points = {}
    for P in points:
        if P.x not in x_to_points:
            x_to_points[P.x] = []
        x_to_points[P.x].append(P)
    x_coords = list(x_to_points.keys())
    # Shuffle deterministically using seed
    rng = DeterministicRNG(seed)
    rng.shuffle(x_coords)
    selected_x = x_coords[:K]
    # For each x, pick one representative (smaller y)
    selected = []
    for x in selected_x:
        pts = x_to_points[x]
        pts.sort(key=lambda p: p.y)
        selected.append(pts[0])
    return selected


class DeterministicRNG:
    """Simple deterministic RNG using SHA-256 counter mode."""
    def __init__(self, seed: int):
        self.counter = 0
        self.seed_bytes = seed.to_bytes(32, 'big')
    
    def next_int(self, n: int) -> int:
        """Return random int in [0, n)."""
        data = self.seed_bytes + self.counter.to_bytes(8, 'big')
        h = hashlib.sha256(data).digest()
        self.counter += 1
        return int.from_bytes(h, 'big') % n
    
    def shuffle(self, lst: List):
        """Fisher-Yates shuffle."""
        for i in range(len(lst) - 1, 0, -1):
            j = self.next_int(i + 1)
            lst[i], lst[j] = lst[j], lst[i]


def count_3_relations(factor_base: List[Point], a: int, p: int) -> Tuple[int, List[Tuple[int, int, int, int, int]]]:
    """Count internal 3-relations P_i + eps_j P_j + eps_k P_k = O.
    Returns (M, relations) where relations are (i, j, k, eps_j, eps_k) with i < j < k.
    Each collinear triple is counted exactly once (deduplicated)."""
    K = len(factor_base)
    # Map from point to index
    point_to_idx = {P: i for i, P in enumerate(factor_base)}
    
    relations_set = set()  # Use frozenset of indices with signs to deduplicate
    relations_list = []
    
    for i in range(K):
        for j in range(i + 1, K):
            # Compute -(P_i + P_j) = third point on line through P_i, P_j
            # We need to check all sign combinations for P_j and P_k
            # Actually: for collinear triples, P_i, P_j, P_k are collinear iff
            # P_i + P_j + P_k = O, so P_k = -(P_i + P_j)
            # But with signs: P_i + eps_j P_j + eps_k P_k = O
            # So eps_k P_k = -(P_i + eps_j P_j), so P_k = -eps_k (P_i + eps_j P_j)
            
            for eps_j in (1, -1):
                Pj = factor_base[j] if eps_j == 1 else factor_base[j].negate(p)
                sum_ij = point_add(factor_base[i], Pj, a, p)
                if sum_ij.is_inf:
                    continue
                # The third point is -sum_ij
                Pk = sum_ij.negate(p)
                if Pk in point_to_idx:
                    k = point_to_idx[Pk]
                    if k > j:  # Ensure i < j < k
                        # Check both signs for eps_k
                        for eps_k in (1, -1):
                            if eps_k == 1 and Pk == factor_base[k]:
                                key = (i, j, k, eps_j, eps_k)
                                if key not in relations_set:
                                    relations_set.add(key)
                                    relations_list.append(key)
                            elif eps_k == -1 and Pk == factor_base[k].negate(p):
                                key = (i, j, k, eps_j, eps_k)
                                if key not in relations_set:
                                    relations_set.add(key)
                                    relations_list.append(key)
    return len(relations_list), relations_list


def build_relation_matrix(relations: List[Tuple[int, int, int, int, int]], K: int, r: int) -> List[List[int]]:
    """Build M x K matrix over F_r where each row has 1 at i, eps_j at j, eps_k at k."""
    M = len(relations)
    A = [[0] * K for _ in range(M)]
    for row_idx, (i, j, k, eps_j, eps_k) in enumerate(relations):
        A[row_idx][i] = 1 % r
        A[row_idx][j] = eps_j % r
        A[row_idx][k] = eps_k % r
    return A


def matrix_rank_fp(A: List[List[int]], r: int) -> int:
    """Compute rank of matrix over F_r using Gaussian elimination."""
    if not A:
        return 0
    M = len(A)
    K = len(A[0])
    # Copy matrix
    B = [row[:] for row in A]
    rank = 0
    row = 0
    for col in range(K):
        # Find pivot
        pivot = -1
        for i in range(row, M):
            if B[i][col] % r != 0:
                pivot = i
                break
        if pivot == -1:
            continue
        # Swap rows
        B[row], B[pivot] = B[pivot], B[row]
        # Normalize pivot row
        inv = mod_inv(B[row][col] % r, r)
        for j in range(col, K):
            B[row][j] = (B[row][j] * inv) % r
        # Eliminate below
        for i in range(M):
            if i != row and B[i][col] % r != 0:
                factor = B[i][col] % r
                for j in range(col, K):
                    B[i][j] = (B[i][j] - factor * B[row][j]) % r
        row += 1
        rank += 1
        if row == M:
            break
    return rank


def matrix_nullspace_fp(A: List[List[int]], r: int) -> List[List[int]]:
    """Compute right nullspace basis of matrix over F_r.
    Returns list of basis vectors (each length K)."""
    if not A:
        K = len(A[0]) if A else 0
        return [[1 if i == j else 0 for j in range(K)] for i in range(K)]
    M = len(A)
    K = len(A[0])
    # Augment with identity for row operations tracking
    # We'll do Gaussian elimination on A^T to get left nullspace, 
    # but it's easier to do elimination on A and track column operations
    B = [row[:] for row in A]
    # Track column operations
    col_ops = [[1 if i == j else 0 for j in range(K)] for i in range(K)]
    
    row = 0
    pivot_cols = []
    for col in range(K):
        # Find pivot
        pivot = -1
        for i in range(row, M):
            if B[i][col] % r != 0:
                pivot = i
                break
        if pivot == -1:
            continue
        # Swap rows
        B[row], B[pivot] = B[pivot], B[row]
        # Normalize pivot row
        inv = mod_inv(B[row][col] % r, r)
        for j in range(col, K):
            B[row][j] = (B[row][j] * inv) % r
        # Eliminate other rows
        for i in range(M):
            if i != row and B[i][col] % r != 0:
                factor = B[i][col] % r
                for j in range(col, K):
                    B[i][j] = (B[i][j] - factor * B[row][j]) % r
        pivot_cols.append(col)
        row += 1
        if row == M:
            break
    
    rank = len(pivot_cols)
    free_cols = [c for c in range(K) if c not in pivot_cols]
    
    # Build nullspace basis
    basis = []
    for free in free_cols:
        vec = [0] * K
        vec[free] = 1
        # Back-substitute
        for i, pivot_col in enumerate(pivot_cols):
            vec[pivot_col] = (-B[i][free]) % r
        basis.append(vec)
    return basis


def verify_kernel_recovers_logs(kernel_vec: List[int], factor_base: List[Point], a: int, p: int, r: int) -> bool:
    """Verify that kernel vector gives discrete logs: d_j such that [d_j]P_1 = ±P_j."""
    if not kernel_vec:
        return False
    K = len(kernel_vec)
    P1 = factor_base[0]
    for j in range(K):
        dj = kernel_vec[j] % r
        # Compute [dj]P1
        Q = scalar_mul(dj, P1, a, p)
        # Check if Q == ±P_j
        if not (Q == factor_base[j] or Q == factor_base[j].negate(p)):
            print(f"  Kernel verification failed at j={j}: dj={dj}, Q={Q}, P_j={factor_base[j]}")
            return False
    return True


def process_curve(p: int, a: int, b: int, r: int, K: int, curve_idx: int) -> Dict:
    """Process a single curve."""
    print(f"\n=== Curve {curve_idx}: p={p}, a={a}, b={b}, r={r}, K={K} ===")
    
    # Verify curve is nonsingular: discriminant != 0
    # For y^2 = x^3 + ax + b, discriminant = -16(4a^3 + 27b^2)
    disc = (-16 * (4 * a * a * a + 27 * b * b)) % p
    if disc == 0:
        raise ValueError(f"Curve {curve_idx} is singular (discriminant = 0)")
    print(f"  Discriminant = {disc} (nonzero, nonsingular)")
    
    # Verify non-anomalous: r != p
    if r == p:
        raise ValueError(f"Curve {curve_idx} is anomalous (r = p)")
    print(f"  Non-anomalous: r={r} != p={p}")
    
    # Verify prime order by point counting
    print(f"  Counting points...")
    actual_r = count_points_naive(a, b, p)
    if actual_r != r:
        raise ValueError(f"Curve {curve_idx}: point count {actual_r} != expected {r}")
    print(f"  Point count verified: r = {r} (prime)")
    
    # Verify r is prime
    def is_prime(n):
        if n < 2:
            return False
        for i in range(2, int(math.sqrt(n)) + 1):
            if n % i == 0:
                return False
        return True
    if not is_prime(r):
        raise ValueError(f"Curve {curve_idx}: r={r} is not prime")
    print(f"  r = {r} is prime")
    
    # Get all affine points
    print(f"  Getting all affine points...")
    all_points = get_all_affine_points(a, b, p)
    print(f"  Found {len(all_points)} affine points (plus point at infinity)")
    
    # Build factor bases
    print(f"  Building interval-x factor base F_x...")
    F_x = build_interval_x_factor_base(all_points, K)
    print(f"    F_x: {len(F_x)} points, x-coords: {[P.x for P in F_x[:10]]}...")
    
    print(f"  Building slope-pencil factor base F_yx...")
    F_yx = build_slope_pencil_factor_base(all_points, K, p)
    print(f"    F_yx: {len(F_yx)} points, x-coords: {[P.x for P in F_yx[:10]]}...")
    
    # Build random control factor bases
    print(f"  Building {N_CONTROLS} random control factor bases...")
    controls = []
    for c in range(N_CONTROLS):
        seed = sha256_seed(SEED_BASE, curve_idx, c)
        F_rand = build_random_factor_base(all_points, K, seed)
        controls.append(F_rand)
    print(f"    Built {len(controls)} controls")
    
    # Count 3-relations for F_x
    print(f"  Counting 3-relations for F_x...")
    M_x, rels_x = count_3_relations(F_x, a, p)
    print(f"    M(F_x) = {M_x}")
    
    # Count 3-relations for F_yx
    print(f"  Counting 3-relations for F_yx...")
    M_yx, rels_yx = count_3_relations(F_yx, a, p)
    print(f"    M(F_yx) = {M_yx}")
    
    # Count 3-relations for controls
    M_controls = []
    for c, F_c in enumerate(controls):
        M_c, _ = count_3_relations(F_c, a, p)
        M_controls.append(M_c)
    print(f"    Control M values: min={min(M_controls)}, max={max(M_controls)}, mean={sum(M_controls)/len(M_controls):.2f}")
    
    # Compute mu(K, r) = 4 * C(K, 3) / (r - 1)
    mu = 4 * K * (K - 1) * (K - 2) / (6 * (r - 1))
    sigma = math.sqrt(mu)
    print(f"  mu(K,r) = {mu:.4f}, sigma = {sigma:.4f}")
    
    # Compute z-scores
    z_x = (M_x - mu) / sigma
    z_yx = (M_yx - mu) / sigma
    z_controls = [(M - mu) / sigma for M in M_controls]
    
    print(f"  z(F_x) = {z_x:.4f}")
    print(f"  z(F_yx) = {z_yx:.4f}")
    print(f"  Control z: min={min(z_controls):.4f}, max={max(z_controls):.4f}, mean={sum(z_controls)/len(z_controls):.4f}")
    
    # Percentiles for controls
    z_sorted = sorted(z_controls)
    p5 = z_sorted[int(0.05 * N_CONTROLS)]
    p95 = z_sorted[int(0.95 * N_CONTROLS)]
    print(f"  Control 5th percentile: {p5:.4f}, 95th percentile: {p95:.4f}")
    
    # F_r-rank for F_x
    print(f"  Computing F_r-rank for F_x...")
    A_x = build_relation_matrix(rels_x, K, r)
    rank_x = matrix_rank_fp(A_x, r)
    print(f"    rank(A_x) = {rank_x} (expected K-1 = {K-1})")
    
    # F_r-rank for F_yx
    print(f"  Computing F_r-rank for F_yx...")
    A_yx = build_relation_matrix(rels_yx, K, r)
    rank_yx = matrix_rank_fp(A_yx, r)
    print(f"    rank(A_yx) = {rank_yx} (expected K-1 = {K-1})")
    
    # Verify kernel recovers discrete logs for F_x
    print(f"  Verifying kernel for F_x...")
    kernel_x = matrix_nullspace_fp(A_x, r)
    print(f"    Nullspace dimension: {len(kernel_x)}")
    kernel_ok_x = False
    if len(kernel_x) == 1:
        kernel_ok_x = verify_kernel_recovers_logs(kernel_x[0], F_x, a, p, r)
        print(f"    Kernel verification: {'PASS' if kernel_ok_x else 'FAIL'}")
    else:
        print(f"    Kernel dimension != 1, cannot verify unique log recovery")
    
    # Verify kernel recovers discrete logs for F_yx
    print(f"  Verifying kernel for F_yx...")
    kernel_yx = matrix_nullspace_fp(A_yx, r)
    print(f"    Nullspace dimension: {len(kernel_yx)}")
    kernel_ok_yx = False
    if len(kernel_yx) == 1:
        kernel_ok_yx = verify_kernel_recovers_logs(kernel_yx[0], F_yx, a, p, r)
        print(f"    Kernel verification: {'PASS' if kernel_ok_yx else 'FAIL'}")
    else:
        print(f"    Kernel dimension != 1, cannot verify unique log recovery")
    
    return {
        'curve_idx': curve_idx,
        'p': p, 'a': a, 'b': b, 'r': r, 'K': K,
        'M_x': M_x, 'M_yx': M_yx,
        'mu': mu, 'sigma': sigma,
        'z_x': z_x, 'z_yx': z_yx,
        'M_controls': M_controls,
        'z_controls': z_controls,
        'p5': p5, 'p95': p95,
        'rank_x': rank_x, 'rank_yx': rank_yx,
        'kernel_ok_x': kernel_ok_x, 'kernel_ok_yx': kernel_ok_yx,
        'expected_rank': K - 1
    }


def main():
    print("=" * 70)
    print("T-10949: Internal 3-relation density and F_r-rank pseudorandomness")
    print("         of interval-x and slope-pencil factor bases")
    print("=" * 70)
    
    results = []
    for idx, (p, a, b, r, K) in enumerate(CURVES):
        try:
            res = process_curve(p, a, b, r, K, idx)
            results.append(res)
        except Exception as e:
            print(f"ERROR on curve {idx}: {e}")
            sys.exit(1)
    
    # Summary
    print("\n" + "=" * 70)
    print("SUMMARY")
    print("=" * 70)
    
    print(f"\n{'Curve':>5} | {'z(F_x)':>8} | {'z(F_yx)':>8} | {'rank_x':>6} | {'rank_yx':>6} | {'ker_x':>5} | {'ker_yx':>5}")
    print("-" * 70)
    z_x_list = []
    z_yx_list = []
    all_rank_ok = True
    all_kernel_ok = True
    for res in results:
        z_x_list.append(res['z_x'])
        z_yx_list.append(res['z_yx'])
        rank_ok = (res['rank_x'] == res['expected_rank'] and res['rank_yx'] == res['expected_rank'])
        kernel_ok = res['kernel_ok_x'] and res['kernel_ok_yx']
        all_rank_ok = all_rank_ok and rank_ok
        all_kernel_ok = all_kernel_ok and kernel_ok
        print(f"{res['curve_idx']:>5} | {res['z_x']:>8.4f} | {res['z_yx']:>8.4f} | {res['rank_x']:>6} | {res['rank_yx']:>6} | {str(res['kernel_ok_x']):>5} | {str(res['kernel_ok_yx']):>5}")
    
    # Pooled mean z-scores
    z_x_mean = sum(z_x_list) / len(z_x_list)
    z_yx_mean = sum(z_yx_list) / len(z_yx_list)
    print(f"\nPooled mean z(F_x) = {z_x_mean:.4f}")
    print(f"Pooled mean z(F_yx) = {z_yx_mean:.4f}")
    
    # Check per-curve |z| <= 3.0
    max_abs_z_x = max(abs(z) for z in z_x_list)
    max_abs_z_yx = max(abs(z) for z in z_yx_list)
    print(f"\nMax |z(F_x)| = {max_abs_z_x:.4f} (threshold: 3.0)")
    print(f"Max |z(F_yx)| = {max_abs_z_yx:.4f} (threshold: 3.0)")
    
    # Check pooled |z_bar| <= 1.25
    print(f"|z_bar(F_x)| = {abs(z_x_mean):.4f} (threshold: 1.25)")
    print(f"|z_bar(F_yx)| = {abs(z_yx_mean):.4f} (threshold: 1.25)")
    
    # Check pooled z within 5th-95th percentile of controls
    # We need to check across all curves... for each curve, check if z is in [p5, p95]
    in_range_x = 0
    in_range_yx = 0
    for res in results:
        if res['p5'] <= res['z_x'] <= res['p95']:
            in_range_x += 1
        if res['p5'] <= res['z_yx'] <= res['p95']:
            in_range_yx += 1
    print(f"\nz(F_x) in [p5, p95] for {in_range_x}/6 curves")
    print(f"z(F_yx) in [p5, p95] for {in_range_yx}/6 curves")
    
    # Rank check
    print(f"\nAll ranks == K-1: {all_rank_ok}")
    print(f"All kernels recover logs: {all_kernel_ok}")
    
    # Verdict
    verdict = "SUPPORT"
    reasons = []
    
    if max_abs_z_x > 3.0 or max_abs_z_yx > 3.0:
        verdict = "REFUTE"
        reasons.append(f"Per-curve |z| exceeds 3.0 (max |z_x|={max_abs_z_x:.4f}, max |z_yx|={max_abs_z_yx:.4f})")
    
    if abs(z_x_mean) > 1.25 or abs(z_yx_mean) > 1.25:
        verdict = "REFUTE"
        reasons.append(f"Pooled |z_bar| exceeds 1.25 (z_bar_x={z_x_mean:.4f}, z_bar_yx={z_yx_mean:.4f})")
    
    if in_range_x < 6 or in_range_yx < 6:
        verdict = "REFUTE"
        reasons.append(f"Not all z-scores within 5th-95th percentile of controls (F_x: {in_range_x}/6, F_yx: {in_range_yx}/6)")
    
    if not all_rank_ok:
        verdict = "REFUTE"
        reasons.append("Not all relation matrices have rank K-1")
    
    if not all_kernel_ok:
        verdict = "REFUTE"
        reasons.append("Not all kernels recover exact discrete logarithms")
    
    print(f"\n{'=' * 70}")
    print(f"VERDICT: {verdict}")
    if reasons:
        for r in reasons:
            print(f"  - {r}")
    else:
        print("  All thresholds satisfied.")
    print(f"{'=' * 70}")
    
    # Save detailed results
    import json
    output = {
        'verdict': verdict,
        'curves': results,
        'pooled': {
            'z_x_mean': z_x_mean,
            'z_yx_mean': z_yx_mean,
            'max_abs_z_x': max_abs_z_x,
            'max_abs_z_yx': max_abs_z_yx,
            'in_range_x': in_range_x,
            'in_range_yx': in_range_yx,
            'all_rank_ok': all_rank_ok,
            'all_kernel_ok': all_kernel_ok
        }
    }
    with open('results_t10949.json', 'w') as f:
        json.dump(output, f, indent=2)
    print(f"\nDetailed results saved to results_t10949.json")
    
    # Write report
    with open('REPORT.md', 'w') as f:
        f.write("# T-10949 Verification Report\n\n")
        f.write(f"**Verdict: {verdict}**\n\n")
        f.write("## Curve Verification\n\n")
        for res in results:
            f.write(f"- Curve {res['curve_idx']} (p={res['p']}, r={res['r']}): nonsingular, non-anomalous, prime order {res['r']} ✓\n")
        f.write("\n## 3-Relation Counts and Z-Scores\n\n")
        f.write("| Curve | K | M(F_x) | M(F_yx) | μ | σ | z(F_x) | z(F_yx) |\n")
        f.write("|-------|---|--------|---------|---|---|--------|---------|\n")
        for res in results:
            f.write(f"| {res['curve_idx']} | {res['K']} | {res['M_x']} | {res['M_yx']} | {res['mu']:.4f} | {res['sigma']:.4f} | {res['z_x']:.4f} | {res['z_yx']:.4f} |\n")
        f.write("\n## Control Statistics\n\n")
        f.write("| Curve | Control z min | Control z max | Control z mean | 5th %ile | 95th %ile |\n")
        f.write("|-------|---------------|---------------|----------------|----------|-----------|\n")
        for res in results:
            f.write(f"| {res['curve_idx']} | {min(res['z_controls']):.4f} | {max(res['z_controls']):.4f} | {sum(res['z_controls'])/len(res['z_controls']):.4f} | {res['p5']:.4f} | {res['p95']:.4f} |\n")
        f.write("\n## F_r-Rank and Kernel Verification\n\n")
        f.write("| Curve | K | rank(A_x) | rank(A_yx) | K-1 | ker_x ok | ker_yx ok |\n")
        f.write("|-------|---|-----------|------------|-----|----------|-----------|\n")
        for res in results:
            f.write(f"| {res['curve_idx']} | {res['K']} | {res['rank_x']} | {res['rank_yx']} | {res['expected_rank']} | {res['kernel_ok_x']} | {res['kernel_ok_yx']} |\n")
        f.write("\n## Pooled Statistics\n\n")
        f.write(f"- Mean z(F_x) = {z_x_mean:.4f}\n")
        f.write(f"- Mean z(F_yx) = {z_yx_mean:.4f}\n")
        f.write(f"- Max |z(F_x)| = {max_abs_z_x:.4f}\n")
        f.write(f"- Max |z(F_yx)| = {max_abs_z_yx:.4f}\n")
        f.write(f"- z(F_x) in [5th, 95th] percentile: {in_range_x}/6 curves\n")
        f.write(f"- z(F_yx) in [5th, 95th] percentile: {in_range_yx}/6 curves\n")
        f.write(f"- All ranks = K-1: {all_rank_ok}\n")
        f.write(f"- All kernels recover exact logs: {all_kernel_ok}\n")
        f.write("\n## Threshold Checks\n\n")
        f.write(f"1. Per-curve |z| ≤ 3.0: **{'PASS' if max_abs_z_x <= 3.0 and max_abs_z_yx <= 3.0 else 'FAIL'}**\n")
        f.write(f"2. Pooled |z̄| ≤ 1.25: **{'PASS' if abs(z_x_mean) <= 1.25 and abs(z_yx_mean) <= 1.25 else 'FAIL'}**\n")
        f.write(f"3. z in [5th, 95th] percentile of controls: **{'PASS' if in_range_x == 6 and in_range_yx == 6 else 'FAIL'}**\n")
        f.write(f"4. Exact rank K-1: **{'PASS' if all_rank_ok else 'FAIL'}**\n")
        f.write(f"5. Kernel recovers exact discrete logs: **{'PASS' if all_kernel_ok else 'FAIL'}**\n")
        f.write(f"\n**Final Verdict: {verdict}**\n")
    
    print(f"Report saved to REPORT.md")
    
    if verdict == "SUPPORT":
        return 0
    else:
        return 1


if __name__ == "__main__":
    sys.exit(main())