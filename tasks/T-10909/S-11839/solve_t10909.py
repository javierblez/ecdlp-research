#!/usr/bin/env python3
"""
T-10909: Simultaneous Diophantine approximation LLL pseudorandomness
of consecutive x([k]P) tuples on prime-order E(F_p)

Tests whether consecutive 4-tuples of x-coordinates along a scalar orbit
on prime-order elliptic curves exhibit statistically significant
simultaneous Diophantine approximation advantage under exact LLL reduction
(delta=3/4) relative to uniform random controls.
"""

import hashlib
import math
import sys
from fractions import Fraction
from typing import List, Tuple, Dict, Any
from dataclasses import dataclass

# ============================================================
# Elliptic Curve Arithmetic
# ============================================================

@dataclass
class EllipticCurve:
    p: int
    a: int
    b: int
    order: int  # prime order r
    
    def __post_init__(self):
        # Verify non-singular: 4*a^3 + 27*b^2 != 0 mod p
        assert (4 * pow(self.a, 3, self.p) + 27 * pow(self.b, 2, self.p)) % self.p != 0


@dataclass
class Point:
    x: int
    y: int
    curve: EllipticCurve
    infinity: bool = False
    
    def __neg__(self):
        if self.infinity:
            return self
        return Point(self.x, (-self.y) % self.curve.p, self.curve)
    
    def __add__(self, other):
        if self.infinity:
            return other
        if other.infinity:
            return self
        if self.x == other.x and (self.y + other.y) % self.curve.p == 0:
            return Point(0, 0, self.curve, infinity=True)
        
        if self.x == other.x and self.y == other.y:
            # Point doubling
            if self.y == 0:
                return Point(0, 0, self.curve, infinity=True)
            lam = (3 * self.x * self.x + self.curve.a) * pow(2 * self.y, -1, self.curve.p) % self.curve.p
        else:
            # Point addition
            lam = (other.y - self.y) * pow(other.x - self.x, -1, self.curve.p) % self.curve.p
        
        x3 = (lam * lam - self.x - other.x) % self.curve.p
        y3 = (lam * (self.x - x3) - self.y) % self.curve.p
        return Point(x3, y3, self.curve)
    
    def __mul__(self, k: int):
        """Scalar multiplication using double-and-add"""
        if k == 0:
            return Point(0, 0, self.curve, infinity=True)
        if k < 0:
            return (-self) * (-k)
        result = Point(0, 0, self.curve, infinity=True)
        addend = self
        while k > 0:
            if k & 1:
                result = result + addend
            addend = addend + addend
            k >>= 1
        return result
    
    __rmul__ = __mul__
    
    def __eq__(self, other):
        if self.infinity and other.infinity:
            return True
        if self.infinity or other.infinity:
            return False
        return self.x == other.x and self.y == other.y and self.curve.p == other.curve.p


def legendre_symbol(a: int, p: int) -> int:
    """Compute Legendre symbol (a|p) using Euler's criterion"""
    if a % p == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def count_points_legendre(curve: EllipticCurve) -> int:
    """Count points on elliptic curve using Legendre symbol sum"""
    p = curve.p
    count = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + curve.a * x + curve.b) % p
        ls = legendre_symbol(rhs, p)
        if ls == 0:
            count += 1
        elif ls == 1:
            count += 2
    return count


def is_prime(n: int) -> bool:
    """Deterministic Miller-Rabin for 32-bit integers"""
    if n < 2:
        return False
    for p in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]:
        if n % p == 0:
            return n == p
    # Write n-1 = d * 2^s
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    # Test bases sufficient for n < 2^32
    for a in [2, 7, 61]:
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


def find_curve_and_point(p: int) -> Tuple[EllipticCurve, Point]:
    """Find smallest b >= 1 giving prime-order curve, and smallest base point"""
    for b in range(1, p):
        # Check non-singular
        if (4 + 27 * b * b) % p == 0:
            continue
        curve = EllipticCurve(p=p, a=1, b=b, order=0)
        r = count_points_legendre(curve)
        # Check Hasse bound
        if abs(r - (p + 1)) > 2 * int(math.sqrt(p)):
            continue
        # Check prime order
        if not is_prime(r):
            continue
        curve.order = r
        
        # Find base point with smallest x >= 1, 0 < y <= (p-1)/2
        for x in range(1, p):
            rhs = (x * x * x + x + b) % p
            ls = legendre_symbol(rhs, p)
            if ls == 1:
                # Find y
                for y in range(1, (p + 1) // 2):
                    if (y * y) % p == rhs:
                        P = Point(x, y, curve)
                        # Verify order
                        if (r * P).infinity:
                            return curve, P
        raise ValueError(f"No valid base point found for p={p}, b={b}")
    raise ValueError(f"No prime-order curve found for p={p}")


# ============================================================
# Exact Rational LLL with delta=3/4 - Reimplemented carefully
# ============================================================

def gram_schmidt(basis: List[List[Fraction]]) -> Tuple[List[List[Fraction]], List[List[Fraction]]]:
    """Exact rational Gram-Schmidt orthogonalization"""
    n = len(basis)
    m = len(basis[0])
    B_star = [[Fraction(0) for _ in range(m)] for _ in range(n)]
    mu = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        B_star[i] = [basis[i][k] for k in range(m)]
        for j in range(i):
            dot_ij = sum(basis[i][k] * B_star[j][k] for k in range(m))
            dot_jj = sum(B_star[j][k] * B_star[j][k] for k in range(m))
            mu[i][j] = dot_ij / dot_jj if dot_jj != 0 else Fraction(0)
            for k in range(m):
                B_star[i][k] -= mu[i][j] * B_star[j][k]
    return B_star, mu


def rational_lll(B: List[List[int]], delta: Fraction = Fraction(3, 4)) -> Tuple[List[List[Fraction]], List[List[Fraction]]]:
    """
    Exact rational LLL reduction (Lenstra-Lenstra-Lovasz, 1982).
    Returns (reduced_basis, unimodular_transform) where U * B_original = B_reduced.
    Recomputes Gram-Schmidt from scratch after every modification for correctness.
    """
    n = len(B)
    m = len(B[0])
    
    # Deep copy basis as Fractions
    B = [[Fraction(x) for x in row] for row in B]
    # Initialize unimodular transform as identity
    U = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    
    # Initial Gram-Schmidt
    B_star, mu = gram_schmidt(B)
    
    k = 1
    while k < n:
        # Size reduction of b_k against b_j for j = k-1 down to 0
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > Fraction(1, 2):
                # Round to nearest integer
                q = int(mu[k][j] + Fraction(1, 2)) if mu[k][j] >= 0 else int(mu[k][j] - Fraction(1, 2))
                # b_k = b_k - q * b_j
                for i in range(m):
                    B[k][i] -= q * B[j][i]
                # U[k] = U[k] - q * U[j]
                for i in range(n):
                    U[k][i] -= q * U[j][i]
                # Recompute Gram-Schmidt from scratch (simpler and more reliable)
                B_star, mu = gram_schmidt(B)
        
        # Lovasz condition: ||b*_k||^2 >= (delta - mu_{k,k-1}^2) * ||b*_{k-1}||^2
        norm_k_sq = sum(B_star[k][i] * B_star[k][i] for i in range(m))
        norm_km1_sq = sum(B_star[k-1][i] * B_star[k-1][i] for i in range(m))
        lhs = norm_k_sq
        rhs = (delta - mu[k][k-1] * mu[k][k-1]) * norm_km1_sq
        
        if lhs >= rhs:
            k += 1
        else:
            # Swap b_k and b_{k-1}
            B[k], B[k-1] = B[k-1], B[k]
            U[k], U[k-1] = U[k-1], U[k]
            # Recompute Gram-Schmidt from scratch
            B_star, mu = gram_schmidt(B)
            k = max(1, k - 1)
    
    return B, U


def det_matrix_frac(M: List[List[Fraction]]) -> Fraction:
    """Compute determinant of matrix using Fraction Gaussian elimination"""
    n = len(M)
    M = [[M[i][j] for j in range(n)] for i in range(n)]  # copy
    det = Fraction(1)
    for i in range(n):
        # Find pivot
        pivot = i
        while pivot < n and M[pivot][i] == 0:
            pivot += 1
        if pivot == n:
            return Fraction(0)
        if pivot != i:
            M[i], M[pivot] = M[pivot], M[i]
            det = -det
        det *= M[i][i]
        piv_val = M[i][i]
        for j in range(i+1, n):
            factor = M[j][i] / piv_val
            for k in range(i, n):
                M[j][k] -= factor * M[i][k]
    return det


def check_lll_invariants(B_orig: List[List[int]], B_red: List[List[Fraction]], U: List[List[Fraction]], p: int, d: int = 4) -> Dict[str, Any]:
    """Verify all LLL invariants for the reduced basis"""
    n = len(B_orig)
    m = len(B_orig[0])
    
    results = {
        'unimodular': True,
        'det_check': True,
        'congruence': True,
        'size_reduction': True,
        'lovasz': True,
        'violations': []
    }
    
    # Convert U to integers for checking U * B_orig == B_red
    U_int = [[int(u) for u in row] for row in U]
    
    # 1. Check unimodularity: U * B_orig == B_red
    for i in range(n):
        for j in range(m):
            val = sum(U_int[i][k] * B_orig[k][j] for k in range(n))
            if Fraction(val) != B_red[i][j]:
                results['unimodular'] = False
                results['violations'].append(f"U*B != B_red at ({i},{j}): {val} != {B_red[i][j]}")
    
    # Check det(U) = +/-1
    det_U = det_matrix_frac(U)
    if abs(det_U) != 1:
        results['unimodular'] = False
        results['violations'].append(f"det(U) = {det_U} != +/-1")
    
    # 2. Check |det(R)| = p^4
    det_R = det_matrix_frac(B_red)
    if abs(det_R) != p ** 4:
        results['det_check'] = False
        results['violations'].append(f"|det(R)| = {abs(det_R)} != p^4 = {p**4}")
    
    # 3. Check congruence: v_{i,m} ≡ q_i u_m (mod p)
    u_vec = B_orig[-1][:4]  # (u_1, u_2, u_3, u_4)
    for i in range(n):
        q_i = B_red[i][4]  # Last coordinate
        if q_i.denominator != 1:
            results['congruence'] = False
            results['violations'].append(f"Row {i}: q_i = {q_i} not integer")
            continue
        q_i_int = int(q_i)
        for m_idx in range(4):
            v_im = B_red[i][m_idx]
            if v_im.denominator != 1:
                results['congruence'] = False
                results['violations'].append(f"Row {i}, col {m_idx}: v = {v_im} not integer")
                continue
            v_im_int = int(v_im)
            if (v_im_int - q_i_int * u_vec[m_idx]) % p != 0:
                results['congruence'] = False
                results['violations'].append(f"Row {i}, col {m_idx}: {v_im_int} ≡ {q_i_int}*{u_vec[m_idx]} (mod {p}) failed")
    
    # 4. Check size-reduction: |mu_{i,j}| <= 1/2 for all j < i
    B_red_frac = [[Fraction(x) for x in row] for row in B_red]
    _, mu = gram_schmidt(B_red_frac)
    for i in range(n):
        for j in range(i):
            if abs(mu[i][j]) > Fraction(1, 2):
                results['size_reduction'] = False
                results['violations'].append(f"Size reduction: |mu[{i}][{j}]| = {abs(mu[i][j])} > 1/2")
    
    # 5. Check Lovasz condition: ||b*_k||^2 >= (delta - mu_{k,k-1}^2) ||b*_{k-1}||^2
    B_star, mu = gram_schmidt(B_red_frac)
    for k in range(1, n):
        norm_k_sq = sum(B_star[k][i] * B_star[k][i] for i in range(m))
        norm_km1_sq = sum(B_star[k-1][i] * B_star[k-1][i] for i in range(m))
        lhs = norm_k_sq
        rhs = (Fraction(3, 4) - mu[k][k-1] * mu[k][k-1]) * norm_km1_sq
        if lhs < rhs:
            results['lovasz'] = False
            results['violations'].append(f"Lovasz condition at k={k}: {lhs} < {rhs}")
    
    return results


# ============================================================
# Lagarias Lattice Construction
# ============================================================

def build_lagarias_lattice(u: Tuple[int, int, int, int], p: int) -> List[List[int]]:
    """
    Build 5x5 Lagarias simultaneous-approximation lattice basis.
    Rows: diag(p, p, p, p, 1) with last row replaced by (u_1, u_2, u_3, u_4, 1)
    """
    B = [
        [p, 0, 0, 0, 0],
        [0, p, 0, 0, 0],
        [0, 0, p, 0, 0],
        [0, 0, 0, p, 0],
        [u[0], u[1], u[2], u[3], 1]
    ]
    return B


def compute_rho_eta(B_red: List[List[Fraction]], p: int, d: int = 4) -> Tuple[float, float]:
    """Compute normalized shortest-vector length rho and log-orthogonality defect eta"""
    # rho = ||b_1||_2 / p^(4/5)
    b1 = B_red[0]
    norm_b1 = math.sqrt(sum(float(x * x) for x in b1))
    rho = norm_b1 / (p ** (4.0 / 5.0))
    
    # eta = ln(p^{-4} * prod_{i=1}^5 ||b_i||_2)
    log_prod = 0.0
    for i in range(5):
        bi = B_red[i]
        norm_bi = math.sqrt(sum(float(x * x) for x in bi))
        log_prod += math.log(norm_bi)
    eta = log_prod - 4 * math.log(p)
    
    return rho, eta


# ============================================================
# SHA-256 Seeded Controls
# ============================================================

def generate_control_batch(p: int, k: int, j: int) -> List[int]:
    """
    Generate one 4-tuple control from SHA-256 digest of "D06-SDA-p-k-j-i"
    for i in {1,2,3,4}.
    """
    result = []
    for i in range(1, 5):
        s = f"D06-SDA-{p}-{k}-{j}-{i}"
        digest = hashlib.sha256(s.encode('ascii')).digest()
        # Convert to integer and reduce mod p
        val = int.from_bytes(digest, 'big') % p
        result.append(val)
    return result


# ============================================================
# Main Experiment
# ============================================================

def run_experiment() -> Dict[str, Any]:
    primes = [10007, 12007, 15013, 18013, 20011, 25013]
    N = 30  # number of windows per curve
    K = 30  # number of control batches per curve
    
    all_results = {
        'curves': [],
        'per_curve': {},
        'pooled': {}
    }
    
    curve_rhos = {}  # p -> list of rho for curve
    curve_etas = {}  # p -> list of eta for curve
    control_rhos = {}  # p -> list of lists (K batches, each N rhos)
    control_etas = {}  # p -> list of lists
    
    total_violations = 0
    
    for p in primes:
        print(f"\n=== Processing p = {p} ===")
        curve, P = find_curve_and_point(p)
        print(f"  Curve: y^2 = x^3 + x + {curve.b} (mod {p})")
        print(f"  Order r = {curve.order} (prime: {is_prime(curve.order)})")
        print(f"  Base point P = ({P.x}, {P.y})")
        print(f"  Hasse bound: |r - (p+1)| = {abs(curve.order - (p+1))} <= {2*int(math.sqrt(p))}")
        
        # Verify [r]P = O
        rP = curve.order * P
        assert rP.infinity, f"Order verification failed: {curve.order}*P != O"
        print(f"  [r]P = O verified")
        
        # Generate curve tuples: j = 0..29, each is (x([4j+1]P), ..., x([4j+4]P))
        curve_tuples = []
        for j in range(N):
            tuple_vals = []
            for offset in range(1, 5):
                k = 4 * j + offset
                kP = k * P
                tuple_vals.append(kP.x)
            curve_tuples.append(tuple(tuple_vals))
        
        # Process curve tuples
        curve_rho_list = []
        curve_eta_list = []
        for j, u in enumerate(curve_tuples):
            B = build_lagarias_lattice(u, p)
            B_red, U = rational_lll(B, Fraction(3, 4))
            
            # Verify invariants
            inv = check_lll_invariants(B, B_red, U, p)
            if not all([inv['unimodular'], inv['det_check'], inv['congruence'], 
                       inv['size_reduction'], inv['lovasz']]):
                total_violations += 1
                print(f"  VIOLATION at curve j={j}: {inv['violations']}")
            elif j == 0:
                print(f"  All invariants verified for j=0")
            
            rho, eta = compute_rho_eta(B_red, p)
            curve_rho_list.append(rho)
            curve_eta_list.append(eta)
        
        curve_rhos[p] = curve_rho_list
        curve_etas[p] = curve_eta_list
        print(f"  Curve rhos: mean={sum(curve_rho_list)/N:.6f}, std={math.sqrt(sum((x - sum(curve_rho_list)/N)**2 for x in curve_rho_list)/N):.6f}")
        print(f"  Curve etas: mean={sum(curve_eta_list)/N:.6f}, std={math.sqrt(sum((x - sum(curve_eta_list)/N)**2 for x in curve_eta_list)/N):.6f}")
        
        # Generate and process control batches
        control_rho_batches = []
        control_eta_batches = []
        for k in range(K):
            batch_rhos = []
            batch_etas = []
            for j in range(N):
                u = tuple(generate_control_batch(p, k, j))
                B = build_lagarias_lattice(u, p)
                B_red, U = rational_lll(B, Fraction(3, 4))
                
                # Verify invariants
                inv = check_lll_invariants(B, B_red, U, p)
                if not all([inv['unimodular'], inv['det_check'], inv['congruence'], 
                           inv['size_reduction'], inv['lovasz']]):
                    total_violations += 1
                    print(f"  VIOLATION at control k={k}, j={j}: {inv['violations']}")
                
                rho, eta = compute_rho_eta(B_red, p)
                batch_rhos.append(rho)
                batch_etas.append(eta)
            control_rho_batches.append(batch_rhos)
            control_eta_batches.append(batch_etas)
        
        control_rhos[p] = control_rho_batches
        control_etas[p] = control_eta_batches
        
        # Compute control statistics
        all_control_rhos = [rho for batch in control_rho_batches for rho in batch]
        all_control_etas = [eta for batch in control_eta_batches for eta in batch]
        ctrl_rho_mean = sum(all_control_rhos) / len(all_control_rhos)
        ctrl_rho_std = math.sqrt(sum((x - ctrl_rho_mean)**2 for x in all_control_rhos) / len(all_control_rhos))
        ctrl_eta_mean = sum(all_control_etas) / len(all_control_etas)
        ctrl_eta_std = math.sqrt(sum((x - ctrl_eta_mean)**2 for x in all_control_etas) / len(all_control_etas))
        
        print(f"  Control rhos: mean={ctrl_rho_mean:.6f}, std={ctrl_rho_std:.6f}")
        print(f"  Control etas: mean={ctrl_eta_mean:.6f}, std={ctrl_eta_std:.6f}")
        
        # Store curve info
        all_results['curves'].append({
            'p': p,
            'b': curve.b,
            'order': curve.order,
            'base_point': (P.x, P.y),
            'curve_rhos': curve_rho_list,
            'curve_etas': curve_eta_list,
            'control_rho_mean': ctrl_rho_mean,
            'control_rho_std': ctrl_rho_std,
            'control_eta_mean': ctrl_eta_mean,
            'control_eta_std': ctrl_eta_std
        })
    
    print(f"\n=== Total invariant violations: {total_violations} ===")
    
    # Compute per-curve z-scores
    z_rhos = {}
    z_etas = {}
    for p in primes:
        curve_data = next(c for c in all_results['curves'] if c['p'] == p)
        curve_rho_mean = sum(curve_data['curve_rhos']) / N
        curve_eta_mean = sum(curve_data['curve_etas']) / N
        
        z_rho = (curve_rho_mean - curve_data['control_rho_mean']) / curve_data['control_rho_std'] if curve_data['control_rho_std'] > 0 else 0
        z_eta = (curve_eta_mean - curve_data['control_eta_mean']) / curve_data['control_eta_std'] if curve_data['control_eta_std'] > 0 else 0
        
        z_rhos[p] = z_rho
        z_etas[p] = z_eta
        curve_data['z_rho'] = z_rho
        curve_data['z_eta'] = z_eta
        print(f"\n  p={p}: z_rho = {z_rho:.6f}, z_eta = {z_eta:.6f}")
    
    # Pooled Stouffer Z-scores
    Z_pool_rho = sum(z_rhos.values()) / math.sqrt(len(primes))
    Z_pool_eta = sum(z_etas.values()) / math.sqrt(len(primes))
    
    all_results['per_curve'] = {p: {'z_rho': z_rhos[p], 'z_eta': z_etas[p]} for p in primes}
    all_results['pooled'] = {'Z_rho': Z_pool_rho, 'Z_eta': Z_pool_eta}
    all_results['total_violations'] = total_violations
    
    print(f"\n=== FINAL RESULTS ===")
    print(f"Per-curve z-scores (rho): {[(p, z_rhos[p]) for p in primes]}")
    print(f"Per-curve z-scores (eta): {[(p, z_etas[p]) for p in primes]}")
    print(f"Max |z_rho| = {max(abs(z) for z in z_rhos.values()):.6f}")
    print(f"Max |z_eta| = {max(abs(z) for z in z_etas.values()):.6f}")
    print(f"Pooled Z_rho = {Z_pool_rho:.6f}")
    print(f"Pooled Z_eta = {Z_pool_eta:.6f}")
    print(f"Total violations: {total_violations}")
    
    # Check thresholds
    clause1 = all(abs(z) <= 3.0 for z in z_rhos.values()) and all(abs(z) <= 3.0 for z in z_etas.values())
    clause2 = abs(Z_pool_rho) <= 2.5 and abs(Z_pool_eta) <= 2.5
    clause3 = total_violations == 0  # Zero violations required
    
    print(f"\nClause 1 (max |z_p| <= 3.0): {'PASS' if clause1 else 'FAIL'}")
    print(f"Clause 2 (|Z_pool| <= 2.5): {'PASS' if clause2 else 'FAIL'}")
    print(f"Clause 3 (zero violations): {'PASS' if clause3 else 'FAIL'}")
    
    all_results['clause1'] = clause1
    all_results['clause2'] = clause2
    all_results['clause3'] = clause3
    all_results['outcome'] = 'supports' if (clause1 and clause2 and clause3) else 'refutes'
    
    return all_results


if __name__ == "__main__":
    results = run_experiment()
    
    # Write report
    import json
    with open('REPORT.md', 'w') as f:
        f.write("# T-10909 Verification Report\n\n")
        f.write(f"**Outcome:** {results['outcome'].upper()}\n\n")
        f.write("## Curves\n\n")
        for c in results['curves']:
            f.write(f"- p={c['p']}: b={c['b']}, order={c['order']}, P=({c['base_point'][0]}, {c['base_point'][1]})\n")
            f.write(f"  - z_rho = {c['z_rho']:.6f}, z_eta = {c['z_eta']:.6f}\n")
        f.write("\n## Pooled Statistics\n\n")
        f.write(f"- Z_pool(rho) = {results['pooled']['Z_rho']:.6f}\n")
        f.write(f"- Z_pool(eta) = {results['pooled']['Z_eta']:.6f}\n")
        f.write(f"\n## Invariant Violations\n\n")
        f.write(f"- Total violations: {results['total_violations']}\n")
        f.write(f"\n## Threshold Checks\n\n")
        f.write(f"- Clause 1 (max |z_p| ≤ 3.0): {'PASS' if results['clause1'] else 'FAIL'}\n")
        f.write(f"- Clause 2 (|Z_pool| ≤ 2.5): {'PASS' if results['clause2'] else 'FAIL'}\n")
        f.write(f"- Clause 3 (zero violations): {'PASS' if results['clause3'] else 'FAIL'}\n")
    
    print(f"\nReport written to REPORT.md")
    print(f"Outcome: {results['outcome']}")
    
    # Also save raw results for verification
    with open('results.json', 'w') as f:
        json.dump(results, f, indent=2, default=str)
    
    sys.exit(0 if results['outcome'] == 'supports' else 1)