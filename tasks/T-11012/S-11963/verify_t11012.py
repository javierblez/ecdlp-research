#!/usr/bin/env python3
"""
T-11012: Isolated-vertex pruning restores exact rank K'-1 of internal 3-relation matrices

This script verifies the hypothesis for 6 curves with 312 factor bases total.
"""

import hashlib
import random
import sys
import json
from typing import List, Tuple, Dict, Set, Optional
from dataclasses import dataclass
from collections import defaultdict

# ============================================================
# Elliptic Curve Arithmetic
# ============================================================

@dataclass(frozen=True)
class Point:
    x: int
    y: int
    infinity: bool = False
    
    def __str__(self):
        if self.infinity:
            return "O"
        return f"({self.x}, {self.y})"
    
    def negate(self, p: int) -> 'Point':
        if self.infinity:
            return self
        return Point(self.x, (-self.y) % p)
    
    def __eq__(self, other):
        if not isinstance(other, Point):
            return False
        return self.x == other.x and self.y == other.y and self.infinity == other.infinity

class EllipticCurve:
    def __init__(self, p: int, a: int, b: int):
        self.p = p
        self.a = a % p
        self.b = b % p
        # Verify nonsingular: 4a^3 + 27b^2 != 0 mod p
        disc = (4 * pow(self.a, 3, p) + 27 * pow(self.b, 2, p)) % p
        if disc == 0:
            raise ValueError(f"Singular curve: discriminant = 0 mod {p}")
    
    def on_curve(self, P: Point) -> bool:
        if P.infinity:
            return True
        lhs = (P.y * P.y) % self.p
        rhs = (P.x * P.x * P.x + self.a * P.x + self.b) % self.p
        return lhs == rhs
    
    def add(self, P: Point, Q: Point) -> Point:
        if P.infinity:
            return Q
        if Q.infinity:
            return P
        if P.x == Q.x and (P.y + Q.y) % self.p == 0:
            return Point(0, 0, True)
        if P.x == Q.x and P.y == Q.y:
            # Point doubling
            if P.y == 0:
                return Point(0, 0, True)
            lam = ((3 * P.x * P.x + self.a) * pow(2 * P.y, -1, self.p)) % self.p
        else:
            lam = ((Q.y - P.y) * pow(Q.x - P.x, -1, self.p)) % self.p
        x3 = (lam * lam - P.x - Q.x) % self.p
        y3 = (lam * (P.x - x3) - P.y) % self.p
        return Point(x3, y3)
    
    def scalar_mul(self, k: int, P: Point) -> Point:
        if k == 0 or P.infinity:
            return Point(0, 0, True)
        if k < 0:
            return self.scalar_mul(-k, P.negate(self.p))
        result = Point(0, 0, True)
        addend = P
        while k > 0:
            if k & 1:
                result = self.add(result, addend)
            addend = self.add(addend, addend)
            k >>= 1
        return result
    
    def all_points(self) -> List[Point]:
        """Return all affine points on the curve."""
        points = [Point(0, 0, True)]  # point at infinity
        for x in range(self.p):
            rhs = (x * x * x + self.a * x + self.b) % self.p
            roots = self._sqrt_mod(rhs)
            for y in roots:
                points.append(Point(x, y))
        return points
    
    def _sqrt_mod(self, n: int) -> List[int]:
        """Tonelli-Shanks algorithm for square roots mod p."""
        if n == 0:
            return [0]
        if self.p == 2:
            return [n]
        # Check if n is a quadratic residue
        if pow(n, (self.p - 1) // 2, self.p) != 1:
            return []
        if self.p % 4 == 3:
            r = pow(n, (self.p + 1) // 4, self.p)
            return [r, (-r) % self.p] if r != (-r) % self.p else [r]
        # Tonelli-Shanks for p % 4 == 1
        q = self.p - 1
        s = 0
        while q % 2 == 0:
            q //= 2
            s += 1
        z = 2
        while pow(z, (self.p - 1) // 2, self.p) != self.p - 1:
            z += 1
        m = s
        c = pow(z, q, self.p)
        t = pow(n, q, self.p)
        r = pow(n, (q + 1) // 2, self.p)
        while t != 1:
            i = 1
            t2 = (t * t) % self.p
            while t2 != 1:
                t2 = (t2 * t2) % self.p
                i += 1
                if i == m:
                    return []
            b = pow(c, 1 << (m - i - 1), self.p)
            m = i
            c = (b * b) % self.p
            t = (t * c) % self.p
            r = (r * b) % self.p
        return [r, (-r) % self.p] if r != (-r) % self.p else [r]
    
    def count_points(self) -> int:
        """Count all points including infinity."""
        return len(self.all_points())

# ============================================================
# Semaev S_3 Relations (Collinear Triples) - Geometric Method
# ============================================================

def find_collinear_triples(curve: EllipticCurve, x_coords: List[int]) -> List[Tuple[int, int, int]]:
    """
    Find all unordered collinear x-triples from the given x-coordinates.
    Three points (x1,y1), (x2,y2), (x3,y3) are collinear iff they sum to O.
    """
    # Build points for each x-coordinate (both y signs)
    x_to_points = defaultdict(list)
    for x in x_coords:
        rhs = (x * x * x + curve.a * x + curve.b) % curve.p
        roots = curve._sqrt_mod(rhs)
        for y in roots:
            x_to_points[x].append(Point(x, y))
    
    triples = []
    x_list = sorted(x_coords)
    n = len(x_list)
    
    for i in range(n):
        xi = x_list[i]
        for j in range(i+1, n):
            xj = x_list[j]
            if xi == xj:
                continue
            # Try all y-sign combinations for Pi, Pj
            for Pi in x_to_points[xi]:
                for Pj in x_to_points[xj]:
                    if Pi.x == Pj.x and Pi.y == Pj.y:
                        continue
                    # Pk = -(Pi + Pj)
                    Psum = curve.add(Pi, Pj)
                    Pk = Psum.negate(curve.p)
                    if Pk.x in x_to_points:
                        # Verify Pk is in our set with correct y
                        for Pk_candidate in x_to_points[Pk.x]:
                            if Pk_candidate == Pk:
                                # Found a collinear triple: Pi + Pj + Pk = O
                                triple = tuple(sorted([xi, xj, Pk.x]))
                                if len(set(triple)) == 3 and triple not in triples:
                                    triples.append(triple)
                                break
    return triples

# ============================================================
# Factor Base Construction
# ============================================================

def build_Fx_base(curve: EllipticCurve, K: int) -> List[int]:
    """Interval-x base: K smallest x-coordinates that have points on the curve."""
    x_coords = []
    for x in range(curve.p):
        rhs = (x*x*x + curve.a*x + curve.b) % curve.p
        if pow(rhs, (curve.p-1)//2, curve.p) == 1 or rhs == 0:
            x_coords.append(x)
            if len(x_coords) >= K:
                break
    return x_coords[:K]

def build_Fyx_base(curve: EllipticCurve, K: int) -> List[int]:
    """Slope-pencil base: K distinct nonzero x-coordinates minimizing min((y/x) mod p, (-y/x) mod p)."""
    candidates = []
    for x in range(1, curve.p):  # nonzero x
        rhs = (x*x*x + curve.a*x + curve.b) % curve.p
        roots = curve._sqrt_mod(rhs)
        if not roots:
            continue
        for y in roots:
            if y == 0:
                continue
            slope = (y * pow(x, -1, curve.p)) % curve.p
            neg_slope = (-y * pow(x, -1, curve.p)) % curve.p
            val = min(slope, neg_slope)
            candidates.append((val, x))
    
    # Sort by val, then by x (boundary ties broken by smallest x)
    candidates.sort(key=lambda t: (t[0], t[1]))
    
    # Take K distinct x-coordinates
    seen = set()
    result = []
    for val, x in candidates:
        if x not in seen:
            seen.add(x)
            result.append(x)
            if len(result) >= K:
                break
    return result[:K]

def build_control_base(curve: EllipticCurve, K: int, control_idx: int) -> List[int]:
    """SHA-256-seeded control base."""
    seed_str = f"T-10949-fu1|p={curve.p}|a={curve.a}|b={curve.b}|r={curve.r}|K={K}|control={control_idx}"
    seed = hashlib.sha256(seed_str.encode()).digest()
    rng = random.Random(seed)
    
    all_x = []
    for x in range(curve.p):
        rhs = (x*x*x + curve.a*x + curve.b) % curve.p
        if pow(rhs, (curve.p-1)//2, curve.p) == 1 or rhs == 0:
            all_x.append(x)
    
    return rng.sample(all_x, K)

# ============================================================
# Relation Matrix Construction
# ============================================================

def build_relation_matrix_signed(curve: EllipticCurve, x_coords: List[int], triples: List[Tuple[int, int, int]]) -> Tuple[List[List[int]], Dict[int, int], Dict[int, int], List[Tuple[Point, Point, Point]]]:
    """
    Build relation matrix with proper signs.
    For each x-coordinate, we choose a canonical point (the one with smaller y).
    Then the matrix entry is +1 if that canonical point is in the relation,
    -1 if its negation is in the relation, 0 otherwise.
    """
    x_to_idx = {x: i for i, x in enumerate(x_coords)}
    K = len(x_coords)
    M = len(triples)
    
    # Choose canonical point for each x: the one with y in [0, (p-1)/2]
    canonical_y = {}
    for x in x_coords:
        rhs = (x*x*x + curve.a*x + curve.b) % curve.p
        roots = curve._sqrt_mod(rhs)
        if not roots:
            continue
        y_canon = min(roots)
        canonical_y[x] = y_canon
    
    matrix = [[0]*K for _ in range(M)]
    relation_points = []  # Store actual points for verification
    
    for row_idx, (x1, x2, x3) in enumerate(triples):
        # Find which y-signs make P1+P2+P3=O
        found = False
        rhs1 = (x1*x1*x1 + curve.a*x1 + curve.b) % curve.p
        roots1 = curve._sqrt_mod(rhs1)
        rhs2 = (x2*x2*x2 + curve.a*x2 + curve.b) % curve.p
        roots2 = curve._sqrt_mod(rhs2)
        rhs3 = (x3*x3*x3 + curve.a*x3 + curve.b) % curve.p
        roots3 = curve._sqrt_mod(rhs3)
        
        for y1 in roots1:
            P1 = Point(x1, y1)
            for y2 in roots2:
                P2 = Point(x2, y2)
                for y3 in roots3:
                    P3 = Point(x3, y3)
                    if curve.add(curve.add(P1, P2), P3).infinity:
                        # Found collinear triple
                        for x, y in [(x1, y1), (x2, y2), (x3, y3)]:
                            idx = x_to_idx[x]
                            if y == canonical_y[x]:
                                matrix[row_idx][idx] = 1
                            else:
                                matrix[row_idx][idx] = -1
                        relation_points.append((P1, P2, P3))
                        found = True
                        break
                if found:
                    break
            if found:
                break
        
        if not found:
            print(f"  WARNING: Could not find collinear points for triple {x1},{x2},{x3}")
    
    return matrix, x_to_idx, canonical_y, relation_points

# ============================================================
# Linear Algebra over F_r
# ============================================================

def rref_mod(matrix: List[List[int]], mod: int) -> Tuple[List[List[int]], List[int]]:
    """Compute RREF of matrix over F_mod. Returns (RREF, pivot_columns)."""
    if not matrix or not matrix[0]:
        return [], []
    M = len(matrix)
    N = len(matrix[0])
    A = [row[:] for row in matrix]
    pivot_cols = []
    row = 0
    for col in range(N):
        # Find pivot
        pivot = -1
        for i in range(row, M):
            if A[i][col] % mod != 0:
                pivot = i
                break
        if pivot == -1:
            continue
        # Swap
        A[row], A[pivot] = A[pivot], A[row]
        # Normalize
        inv = pow(A[row][col], -1, mod)
        for j in range(col, N):
            A[row][j] = (A[row][j] * inv) % mod
        # Eliminate other rows
        for i in range(M):
            if i != row and A[i][col] != 0:
                factor = A[i][col]
                for j in range(col, N):
                    A[i][j] = (A[i][j] - factor * A[row][j]) % mod
        pivot_cols.append(col)
        row += 1
        if row == M:
            break
    return A, pivot_cols

def matrix_rank_mod(matrix: List[List[int]], mod: int) -> int:
    """Compute rank of matrix over F_mod."""
    _, pivot_cols = rref_mod(matrix, mod)
    return len(pivot_cols)

def matrix_kernel_mod(matrix: List[List[int]], mod: int) -> List[List[int]]:
    """Compute kernel (nullspace) basis of matrix over F_mod using RREF."""
    if not matrix or not matrix[0]:
        return []
    M = len(matrix)
    N = len(matrix[0])
    rref, pivot_cols = rref_mod(matrix, mod)
    
    # Free columns
    free_cols = [c for c in range(N) if c not in pivot_cols]
    if not free_cols:
        return []
    
    # Build kernel basis
    kernel = []
    for free in free_cols:
        vec = [0] * N
        vec[free] = 1
        # For each pivot column, find its row in RREF and read the value at free column
        for i, pc in enumerate(pivot_cols):
            vec[pc] = (-rref[i][free]) % mod
        kernel.append(vec)
    return kernel

def matrix_mul_vec(matrix: List[List[int]], vec: List[int], mod: int) -> List[int]:
    """Multiply matrix by vector mod mod."""
    result = []
    for row in matrix:
        s = sum(row[j] * vec[j] for j in range(len(vec))) % mod
        result.append(s)
    return result

def compute_all_logs_bruteforce(curve: EllipticCurve, generator: Point, order: int) -> Dict[Tuple[int, int], int]:
    """Compute discrete logs by brute force (for small order)."""
    logs = {}
    current = Point(0, 0, True)
    for k in range(order):
        if not current.infinity:
            logs[(current.x, current.y)] = k
        current = curve.add(current, generator)
    return logs

def find_generator(curve: EllipticCurve, order: int) -> Optional[Point]:
    """Find a generator of the curve (point of order = order)."""
    all_points = curve.all_points()
    for P in all_points:
        if not P.infinity and curve.scalar_mul(order, P).infinity:
            is_gen = True
            for d in range(2, int(order**0.5)+1):
                if order % d == 0:
                    if curve.scalar_mul(d, P).infinity or curve.scalar_mul(order//d, P).infinity:
                        is_gen = False
                        break
            if is_gen:
                return P
    return None

# ============================================================
# Main Verification
# ============================================================

@dataclass
class CurveParams:
    p: int
    a: int
    b: int
    r: int
    K: int

CURVES = [
    CurveParams(2003, 1, 20, 2083, 68),
    CurveParams(4001, 1, 27, 4019, 95),
    CurveParams(6007, 1, 38, 6073, 116),
    CurveParams(8009, 1, 77, 7919, 133),
    CurveParams(10007, 1, 28, 9851, 148),
    CurveParams(15013, 1, 35, 15073, 184),
]

NUM_CONTROLS = 50

def verify_curve(curve_params: CurveParams) -> Dict:
    """Verify all criteria for a single curve."""
    p, a, b, r, K = curve_params.p, curve_params.a, curve_params.b, curve_params.r, curve_params.K
    
    print(f"\n=== Curve p={p}, a={a}, b={b}, r={r}, K={K} ===")
    
    curve = EllipticCurve(p, a, b)
    curve.r = r
    
    results = {
        "curve": {"p": p, "a": a, "b": b, "r": r, "K": K},
        "curve_verification": {},
        "bases": [],
        "all_passed": True,
        "counterexamples": []
    }
    
    # 1. Verify curve properties
    print("  Verifying curve properties...")
    disc = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
    point_count = curve.count_points()
    is_prime_r = all(r % d != 0 for d in range(2, int(r**0.5)+1))
    r_ne_p = (r != p)
    r_eq_count = (r == point_count)
    
    results["curve_verification"] = {
        "discriminant_nonzero": disc != 0,
        "discriminant": disc,
        "point_count": point_count,
        "r_is_prime": is_prime_r,
        "r_ne_p": r_ne_p,
        "r_eq_count": r_eq_count,
    }
    
    curve_ok = disc != 0 and is_prime_r and r_ne_p and r_eq_count
    results["curve_verification"]["all_ok"] = curve_ok
    print(f"    Discriminant: {disc} (nonzero: {disc != 0})")
    print(f"    Point count: {point_count} (r={r}, match: {r_eq_count})")
    print(f"    r prime: {is_prime_r}, r!=p: {r_ne_p}")
    
    if not curve_ok:
        results["all_passed"] = False
        results["counterexamples"].append({
            "type": "curve_verification_failed",
            "curve": {"p": p, "a": a, "b": b, "r": r, "K": K},
            "details": results["curve_verification"]
        })
        return results
    
    # Find a generator
    generator = find_generator(curve, r)
    if generator is None:
        print("  ERROR: Could not find generator!")
        results["all_passed"] = False
        return results
    
    print(f"  Generator: {generator}")
    
    # Precompute all discrete logs for this curve
    all_logs = compute_all_logs_bruteforce(curve, generator, r)
    print(f"  Precomputed {len(all_logs)} discrete logs")
    
    # 2. Test all factor bases
    base_configs = [
        ("F_x", "structured", lambda: build_Fx_base(curve, K)),
        ("F_yx", "structured", lambda: build_Fyx_base(curve, K)),
    ]
    for c in range(NUM_CONTROLS):
        base_configs.append((f"control_{c}", "control", lambda c=c: build_control_base(curve, K, c)))
    
    for base_name, base_type, base_fn in base_configs:
        print(f"  Testing base: {base_name} ({base_type})")
        x_coords = base_fn()
        
        # Find collinear triples
        triples = find_collinear_triples(curve, x_coords)
        print(f"    Found {len(triples)} collinear triples")
        
        # Build relation matrix
        matrix, x_to_idx, canonical_y, relation_points = build_relation_matrix_signed(curve, x_coords, triples)
        M = len(matrix)
        K_full = len(x_coords)
        
        # Count relation pair hits = 3 * deduplicated triples
        relation_pair_hits = sum(sum(1 for v in row if v != 0) for row in matrix)
        expected_hits = 3 * len(triples)
        hits_match = (relation_pair_hits == expected_hits)
        
        # Find non-isolated columns (columns with at least one non-zero entry)
        non_isolated_cols = [j for j in range(K_full) if any(matrix[i][j] != 0 for i in range(M))]
        K_prime = len(non_isolated_cols)
        
        # Restrict matrix to non-isolated columns
        if K_prime > 0:
            restricted_matrix = [[row[j] for j in non_isolated_cols] for row in matrix]
        else:
            restricted_matrix = []
        
        # Compute rank of restricted matrix
        rank = matrix_rank_mod(restricted_matrix, r) if K_prime > 0 else 0
        expected_rank = K_prime - 1 if K_prime > 0 else 0
        rank_ok = (rank == expected_rank)
        
        print(f"    K={K_full}, K'={K_prime}, M={M}, rank={rank}, expected_rank={expected_rank}, rank_ok={rank_ok}")
        print(f"    Relation hits: {relation_pair_hits} vs expected {expected_hits}, match={hits_match}")
        
        # Verify kernel recovers discrete logs
        kernel_ok = True
        kernel_details = {}
        if K_prime > 0:
            kernel = matrix_kernel_mod(restricted_matrix, r)
            if len(kernel) == 1:
                d = kernel[0]
                
                # Verify M*d = 0
                check = matrix_mul_vec(restricted_matrix, d, r)
                kernel_valid = all(v == 0 for v in check)
                
                # Normalize: make first non-zero entry = 1
                first_nz = next((i for i, v in enumerate(d) if v != 0), None)
                if first_nz is not None:
                    inv = pow(d[first_nz], -1, r)
                    d_norm = [(v * inv) % r for v in d]
                    
                    # Base point is the canonical point of first non-isolated column with non-zero kernel entry
                    base_col = non_isolated_cols[first_nz]
                    base_x = x_coords[base_col]
                    base_y = canonical_y[base_x]
                    P_base = Point(base_x, base_y)
                    
                    # Verify d_j * P_base = P_j for all non-isolated columns
                    consistent = True
                    for idx, col in enumerate(non_isolated_cols):
                        x = x_coords[col]
                        y = canonical_y[x]
                        P = Point(x, y)
                        expected_P = curve.scalar_mul(d_norm[idx], P_base)
                        ok = (expected_P.x == P.x and expected_P.y == P.y)
                        if not ok:
                            # Check if it's the negation (sign difference)
                            ok = (expected_P.x == P.x and expected_P.y == (-P.y) % p)
                        if not ok:
                            consistent = False
                            break
                    
                    kernel_ok = kernel_valid and consistent
                    kernel_details = {
                        "kernel_dim": len(kernel),
                        "kernel_valid": kernel_valid,
                        "normalized_kernel_first": d_norm[:5],
                        "consistent_with_dlogs": consistent,
                        "base_point": str(P_base),
                    }
                    print(f"    Kernel dim: {len(kernel)}, valid: {kernel_valid}, consistent: {consistent}")
                else:
                    kernel_ok = False
                    kernel_details = {
                        "kernel_dim": len(kernel),
                        "error": "All-zero kernel vector"
                    }
                    print(f"    Kernel dim: {len(kernel)} (all-zero)")
            else:
                kernel_ok = False
                kernel_details = {
                    "kernel_dim": len(kernel),
                    "error": f"Expected 1-dim kernel, got {len(kernel)}"
                }
                print(f"    Kernel dim: {len(kernel)} (expected 1)")
        else:
            kernel_details = {"kernel_dim": 0, "note": "K'=0, no kernel to check"}
        
        base_result = {
            "name": base_name,
            "type": base_type,
            "K": K_full,
            "K_prime": K_prime,
            "M": M,
            "triples": len(triples),
            "relation_hits": relation_pair_hits,
            "expected_hits": expected_hits,
            "hits_match": hits_match,
            "rank": rank,
            "expected_rank": expected_rank,
            "rank_ok": rank_ok,
            "kernel_ok": kernel_ok,
            "kernel_details": kernel_details,
        }
        results["bases"].append(base_result)
        
        if not (hits_match and rank_ok and kernel_ok):
            results["all_passed"] = False
            results["counterexamples"].append({
                "type": "base_failed",
                "curve": {"p": p, "a": a, "b": b, "r": r, "K": K},
                "base": base_result
            })
            print(f"    *** FAILED ***")
        else:
            print(f"    OK")
    
    return results

def main():
    print("=" * 60)
    print("T-11012 Verification: Isolated-vertex pruning restores exact rank K'-1")
    print("=" * 60)
    
    all_results = {
        "task": "T-11012",
        "curves": [],
        "summary": {
            "total_bases": 0,
            "passed_bases": 0,
            "failed_bases": 0,
            "all_curves_ok": True,
            "all_bases_ok": True,
        }
    }
    
    for curve_params in CURVES:
        result = verify_curve(curve_params)
        all_results["curves"].append(result)
        
        for base in result["bases"]:
            all_results["summary"]["total_bases"] += 1
            if base["hits_match"] and base["rank_ok"] and base["kernel_ok"]:
                all_results["summary"]["passed_bases"] += 1
            else:
                all_results["summary"]["failed_bases"] += 1
                all_results["summary"]["all_bases_ok"] = False
        
        if not result["curve_verification"]["all_ok"]:
            all_results["summary"]["all_curves_ok"] = False
    
    # Print summary
    print("\n" + "=" * 60)
    print("SUMMARY")
    print("=" * 60)
    print(f"Total bases tested: {all_results['summary']['total_bases']}")
    print(f"Passed: {all_results['summary']['passed_bases']}")
    print(f"Failed: {all_results['summary']['failed_bases']}")
    print(f"All curves OK: {all_results['summary']['all_curves_ok']}")
    print(f"All bases OK: {all_results['summary']['all_bases_ok']}")
    
    if all_results["summary"]["failed_bases"] > 0:
        print("\nCOUNTEREXAMPLES:")
        for curve_result in all_results["curves"]:
            for ce in curve_result["counterexamples"]:
                print(json.dumps(ce, indent=2))
    
    # Save detailed results
    with open("results_t11012.json", "w") as f:
        json.dump(all_results, f, indent=2)
    print("\nDetailed results saved to results_t11012.json")
    
    # Generate REPORT.md
    generate_report(all_results)
    
    return 0 if all_results["summary"]["all_bases_ok"] and all_results["summary"]["all_curves_ok"] else 1

def generate_report(results: Dict):
    """Generate REPORT.md"""
    with open("REPORT.md", "w") as f:
        f.write("# T-11012 Verification Report\n\n")
        f.write("**Task**: Isolated-vertex pruning restores exact rank K'-1 of internal 3-relation matrices\n\n")
        f.write(f"**Date**: 2027-01-02\n\n")
        
        f.write("## Summary\n\n")
        s = results["summary"]
        f.write(f"- Total factor bases tested: {s['total_bases']}\n")
        f.write(f"- Passed all criteria: {s['passed_bases']}\n")
        f.write(f"- Failed: {s['failed_bases']}\n")
        f.write(f"- All 6 curves verified: {s['all_curves_ok']}\n")
        f.write(f"- All 312 bases satisfy hypothesis: {s['all_bases_ok']}\n\n")
        
        outcome = "supports" if s["all_bases_ok"] and s["all_curves_ok"] else "refutes"
        f.write(f"**Outcome**: {outcome.upper()}\n\n")
        
        f.write("## Curve Verification\n\n")
        for cr in results["curves"]:
            cv = cr["curve_verification"]
            c = cr["curve"]
            f.write(f"### Curve p={c['p']}, a={c['a']}, b={c['b']}, r={c['r']}, K={c['K']}\n\n")
            f.write(f"- Discriminant: {cv['discriminant']} (nonzero: {cv['discriminant_nonzero']})\n")
            f.write(f"- Point count: {cv['point_count']} (r={c['r']}, match: {cv['r_eq_count']})\n")
            f.write(f"- r is prime: {cv['r_is_prime']}\n")
            f.write(f"- r != p: {cv['r_ne_p']}\n")
            f.write(f"- All OK: {cv['all_ok']}\n\n")
        
        f.write("## Base Results\n\n")
        for cr in results["curves"]:
            c = cr["curve"]
            f.write(f"### Curve p={c['p']}\n\n")
            f.write("| Base | Type | K | K' | M | Triples | Hits | Exp Hits | Match | Rank | Exp Rank | OK | Kernel OK |\n")
            f.write("|------|------|---|----|---|---------|------|----------|-------|------|----------|----|-----------|\n")
            for base in cr["bases"]:
                f.write(f"| {base['name']} | {base['type']} | {base['K']} | {base['K_prime']} | {base['M']} | {base['triples']} | ")
                f.write(f"{base['relation_hits']} | {base['expected_hits']} | {base['hits_match']} | ")
                f.write(f"{base['rank']} | {base['expected_rank']} | {base['rank_ok']} | {base['kernel_ok']} |\n")
            f.write("\n")
        
        if s["failed_bases"] > 0:
            f.write("## Counterexamples\n\n")
            for cr in results["curves"]:
                for ce in cr["counterexamples"]:
                    f.write(f"### {ce['type']}\n\n")
                    f.write("```json\n")
                    f.write(json.dumps(ce, indent=2))
                    f.write("\n```\n\n")
        
        f.write("## Reproduction\n\n")
        f.write("```bash\n")
        f.write("python3 verify_t11012.py\n")
        f.write("```\n")

if __name__ == "__main__":
    sys.exit(main())