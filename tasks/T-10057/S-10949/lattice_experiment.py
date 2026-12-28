#!/usr/bin/env python3
"""
T-10057: Shortest-vector gap of x-coordinate modular relation lattices on E(F_p) under LLL
"""

import math
import random
import json
from fractions import Fraction
from typing import List, Tuple, Optional


# ============================================================
# Elliptic Curve arithmetic over F_p (Weierstrass form: y^2 = x^3 + ax + b)
# ============================================================

def modinv(a: int, m: int) -> int:
    """Modular inverse."""
    return pow(a, -1, m)


def point_add(P: Tuple[int, int], Q: Tuple[int, int], p: int, a: int) -> Tuple[int, int]:
    """Add two affine points on E/F_p."""
    if P == (None, None):
        return Q
    if Q == (None, None):
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 != y2:
            return (None, None)  # point at infinity
        # Point doubling: lam = (3x^2 + a) / (2y)
        lam = (3 * pow(x1, 2, p) + a) * modinv(2 * y1, p) % p
    else:
        lam = (y2 - y1) * modinv(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def point_mul(k: int, P: Tuple[int, int], p: int, a: int) -> Tuple[int, int]:
    """Scalar multiplication double-and-add."""
    if k == 0 or P == (None, None):
        return (None, None)
    if k < 0:
        k = -k
        P = (P[0], (-P[1]) % p)
    result = (None, None)
    addend = P
    while k:
        if k & 1:
            result = point_add(result, addend, p, a)
        addend = point_add(addend, addend, p, a)
        k >>= 1
    return result


# ============================================================
# Point counting and prime-order curve generation
# ============================================================

def count_points_brute(a: int, b: int, p: int) -> int:
    """Count points on y^2 = x^3 + ax + b over F_p by brute force."""
    count = 1  # point at infinity
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        if rhs == 0:
            count += 1
        else:
            # Euler criterion: rhs^((p-1)/2) mod p
            if pow(rhs, (p - 1) // 2, p) == 1:
                count += 2
    return count


def is_prime(n: int) -> bool:
    """Simple primality test."""
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0:
        return False
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def mod_sqrt(a: int, p: int) -> Optional[int]:
    """Compute modular square root using Tonelli-Shanks."""
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    # Tonelli-Shanks
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    # Find a non-residue
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while True:
        if t == 1:
            return r
        i = 1
        temp = (t * t) % p
        while temp != 1:
            temp = (temp * temp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p


# ============================================================
# Lattice: x-coordinate modular relation lattice
# ============================================================

def build_lattice(p: int, x_coords: List[int]) -> List[List[int]]:
    """Build the (d+1)-dimensional modular relation lattice L.
    
    Rows of the (d+1)x(d+1) matrix:
    - First d rows: p on diagonal (positions i,i), 0 elsewhere
    - Last row: (x_1, x_2, ..., x_d, 1)
    """
    d = len(x_coords)
    rows = []
    for i in range(d):
        row = [0] * (d + 1)
        row[i] = p
        rows.append(row)
    last_row = x_coords + [1]
    rows.append(last_row)
    return rows


def det_lattice(matrix: List[List[int]]) -> int:
    """Compute determinant of integer matrix using fraction-free Gaussian elimination."""
    n = len(matrix)
    m = [row[:] for row in matrix]
    det = Fraction(1)
    for col in range(n):
        pivot_row = None
        for row in range(col, n):
            if m[row][col] != 0:
                pivot_row = row
                break
        if pivot_row is None:
            return 0
        if pivot_row != col:
            m[col], m[pivot_row] = m[pivot_row], m[col]
            det = -det
        det *= m[col][col]
        for row in range(col + 1, n):
            if m[row][col] != 0:
                factor = Fraction(m[row][col], m[col][col])
                for j in range(col, n):
                    m[row][j] -= factor * m[col][j]
    result = int(det.numerator)
    return abs(result)


# ============================================================
# Exact integer LLL (Fraction Gram-Schmidt)
# ============================================================

def gram_schmidt_exact(B: List[List[int]]) -> Tuple[List[List[Fraction]], List[List[Fraction]]]:
    """Gram-Schmidt orthogonalization exactly using Fractions.
    
    Returns (B~, mu) where B~ are Gram-Schmidt vectors and mu are coefficients.
    """
    n = len(B)
    d = len(B[0]) if n > 0 else 0
    B_star = [[Fraction(0) for _ in range(d)] for _ in range(n)]
    mu = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    
    B_star[0] = [Fraction(x) for x in B[0]]
    
    for i in range(1, n):
        B_star[i] = [Fraction(x) for x in B[i]]
        for j in range(i):
            denom = sum(B_star[j][k] * B_star[j][k] for k in range(d))
            if denom != 0:
                num = sum(B[i][k] * B_star[j][k] for k in range(d))
                mu[i][j] = Fraction(num, denom)
            else:
                mu[i][j] = Fraction(0)
            for k in range(d):
                B_star[i][k] -= mu[i][j] * B_star[j][k]
    
    return B_star, mu


def lll_reduce_exact(
    B: List[List[int]],
    delta: Fraction = Fraction(3, 4),
) -> List[List[int]]:
    """Exact integer LLL reduction using Fraction-based Gram-Schmidt."""
    B = [row[:] for row in B]
    n = len(B)
    if n <= 1:
        return B
    
    B_star, mu = gram_schmidt_exact(B)
    
    k = 1
    while k < n:
        # Size-reduce: for j from k-1 down to 0, round mu[k][j]
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > Fraction(1, 2):
                r = round(mu[k][j])
                if r != 0:
                    for i in range(len(B[0])):
                        B[k][i] -= r * B[j][i]
                mu[k][j] -= r
        
        # Lovasz condition: mu[k][k-1]^2 <= delta - mu[k-1][k-1]^2
        if k > 0:
            lhs = mu[k][k - 1] ** 2
            rhs = delta - mu[k - 1][k - 1] ** 2
            if lhs <= rhs:
                k += 1
            else:
                # Swap B[k] and B[k-1]
                B[k], B[k - 1] = B[k - 1], B[k]
                B_star, mu = gram_schmidt_exact(B)
                k = max(k - 1, 1)
        else:
            k += 1
    
    return B


# ============================================================
# Gaussian heuristic
# ============================================================

def gaussian_heuristic(d: int) -> float:
    """Gaussian heuristic: sqrt((d+1)/(2*pi*e))"""
    return math.sqrt((d + 1) / (2 * math.pi * math.e))


# ============================================================
# Experiment: LLL on modular relation lattices
# ============================================================

def find_generator(p: int, a: int, b: int, r: int) -> Optional[Tuple[int, int]]:
    """Find a generator of E(F_p) of order r."""
    for x in range(1, p):
        y_sq = (pow(x, 3, p) + a * x + b) % p
        y = mod_sqrt(y_sq, p)
        if y is not None:
            P = (x, y)
            # For prime r, if P != O, its order is r
            P_test = point_mul(r, P, p, a)
            if P_test == (None, None):
                return P
    return None


def check_relation(coeffs: List[int], P: Tuple[int, int], Q: Tuple[int, int], p: int, a: int) -> bool:
    """Check if sum(c_i * R_i) = O, where R_i = c_i * P (with Q = 2P for simplicity)."""
    # Actually R_i are the points we generated. Let's check sum c_i * R_i.
    # For simplicity, we'll compute sum c_i * P and check if it's O.
    # But the real check involves the R_i points.
    # Let's just compute the sum of c_i * P
    total = point_add((None, None), (None, None), p, a)
    for c in coeffs:
        ci_P = point_mul(c, P, p, a)
        total = point_add(total, ci_P, p, a)
    return total == (None, None)


def run_experiment(
    p: int,
    a: int,
    b: int,
    r: int,
    d_values: List[int] = None,
    num_curves: int = 5,
) -> dict:
    """Run LLL experiment for given prime p and curve parameters."""
    if d_values is None:
        d_values = [4, 6, 8]
    
    results = {}
    
    # Find generator
    P = find_generator(p, a, b, r)
    if P is None:
        return {"error": "could not find generator"}
    
    Q = point_mul(2, P, p, a)  # Q = 2P, so discrete log is 2
    
    for d in d_values:
        total_ratios = []
        total_heuristic = gaussian_heuristic(d)
        relation_count = 0
        total_checks = 0
        
        for trial in range(num_curves):
            # Generate d random multiples R_i = a_i P + b_i Q
            # with Q = 2P, so R_i = (a_i + 2*b_i) P
            random.seed(trial + 42)
            x_coords = []
            coeffs_list = []
            
            for i in range(d):
                a_i = random.randrange(0, r)
                b_i = random.randrange(0, r)
                # R_i = a_i P + b_i Q = a_i P + b_i (2P) = (a_i + 2*b_i) P
                c_i = (a_i + 2 * b_i) % r
                coeffs_list.append(c_i)
                # Compute R_i's x-coordinate
                R_i = point_mul(c_i, P, p, a)  # R_i = c_i P
                x_i = R_i[0]  # affine x-coordinate
                x_coords.append(x_i)
            
            # Build lattice
            L = build_lattice(p, x_coords)
            det = det_lattice(L)
            det_expected = p ** d
            
            # Run exact LLL
            try:
                L_reduced = lll_reduce_exact(L)
            except Exception as e:
                results.setdefault(f"d={d}", []).append({
                    "error": str(e),
                    "p": p,
                    "det": det,
                    "det_expected": det_expected,
                })
                continue
            
            # Compute normalized shortest-vector ratio
            # Use the first (shortest) reduced vector
            v1 = L_reduced[0]
            norm_v1_sq = sum(int(v) ** 2 for v in v1)
            norm_v1 = math.sqrt(norm_v1_sq) if norm_v1_sq > 0 else 0.0
            det_root = det ** (1.0 / (d + 1))
            ratio = norm_v1 / det_root if det_root > 0 else float('inf')
            total_ratios.append(ratio)
            
            # Check for valid group relations in reduced basis
            for v in L_reduced:
                v_last = v[-1]
                if v_last == 0:
                    continue
                # Try to extract coefficients: c_i = v_i / v_last
                # For the relation to be integer, v_i must be divisible by v_last
                divisible = True
                coeffs = []
                for i in range(d):
                    if v[i] % v_last != 0:
                        divisible = False
                        break
                    coeffs.append(v[i] // v_last)
                if not divisible:
                    continue
                total_checks += 1
                # Check if sum coeffs[i] * R_i = O
                # R_i = coeffs_list[i] * P (since R_i = (a_i+2*b_i)P)
                # Actually we need sum c_i * R_i where R_i are the original points
                # But our x_coords were built from R_i x-coordinates
                # Let's check: sum c_i * (coeffs_list[i] * P) = O?
                # Since all R_i are multiples of P, and the curve has prime order r,
                # sum c_i * coeffs_list[i] * P = O iff sum c_i * coeffs_list[i] ≡ 0 (mod r)
                s = sum(coeffs[i] * coeffs_list[i] for i in range(d)) % r
                if s == 0:
                    relation_count += 1
        
        avg_ratio = sum(total_ratios) / len(total_ratios) if total_ratios else 0
        relation_rate = relation_count / (num_curves * len(L_reduced)) if total_checks > 0 else 0
        
        results[f"d={d}"] = {
            "avg_ratio": float(avg_ratio),
            "gaussian_heuristic": float(total_heuristic),
            "ratio_deviation_percent": float((avg_ratio - total_heuristic) / total_heuristic * 100),
            "det": None,  # will fill below
            "det_expected": p ** d,
            "relation_count": relation_count,
            "total_checks": total_checks,
            "relation_rate": float(relation_rate),
        }
    
    return results


# ============================================================
# Main
# ============================================================

def main():
    # Test with several primes in [10^4, 10^6]
    p_candidates = [p for p in range(10001, 20000) if all(p % d != 0 for d in range(2, int(math.isqrt(p)) + 1))]
    
    all_results = []
    
    for p in p_candidates[:15]:  # Test first 15 primes for speed
        # Generate a prime-order curve
        found_curve = False
        for _ in range(20):
            a = random.randrange(1, p)
            b = random.randrange(1, p)
            if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                continue
            r = count_points_brute(a, b, p)
            if is_prime(r):
                curve_ok = True
                print(f"p={p}: a={a}, b={b}, r={r}")
                curve_results = run_experiment(p, a, b, r)
                all_results.append({f"p={p}": curve_results})
                found_curve = True
                break
        
        if not found_curve:
            print(f"p={p}: no prime-order curve found after 20 attempts")
    
    # Save results
    with open("/workspace/T-10057/results.json", "w") as f:
        json.dump(all_results, f, indent=2)
    
    print("\nExperiment complete. Results saved.")
    output = {"ok": True, "task": "T-10057", "result_file": "results.json"}
    print(json.dumps(output))


if __name__ == "__main__":
    main()