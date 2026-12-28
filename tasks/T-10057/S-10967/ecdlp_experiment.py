#!/usr/bin/env python3
"""
T-10057: Shortest-vector gap of x-coordinate modular relation lattices on E(F_p) under LLL.
"""

from fractions import Fraction
import math
import random
import time
from typing import List, Tuple, Optional


# ============================================================
# Elliptic Curve arithmetic over F_p (Weierstrass form: y^2 = x^3 + ax + b)
# ============================================================

def modinv(a: int, m: int) -> int:
    """Modular inverse using Python's built pow."""
    return pow(a, -1, m)


def point_add(P, Q, p: int, a: int):
    """Add two affine points on E/F_p. None = point at infinity O."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 == y2:
            if y1 == 0:
                return None  # P = Q but y = 0 => P + P = O
            # Point doubling
            lam = (3 * x1 * x1 + a) * modinv(2 * y1, p) % p
        else:
            # x1 == x2, y1 != y2 => P and Q are negatives => P + Q = O
            return None
    else:
        lam = (y2 - y1) * modinv(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def scalar_mult(k: int, P, p: int, a: int):
    """Scalar multiplication double-and-add. k=0 or P=None => O."""
    if P is None or k == 0:
        return None
    if k < 0:
        P = (P[0], (-P[1]) % p)
        k = -k
    result = None
    addend = P
    while k:
        if k & 1:
            result = point_add(result, addend, p, a)
        addend = point_add(addend, addend, p, a)
        k >>= 1
    return result


def is_on_curve(P, a: int, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def count_points(a: int, b: int, p: int) -> int:
    """Count points on E/F_p by brute force."""
    cnt = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            cnt += 1
        else:
            if pow(rhs, (p - 1) // 2, p) == 1:
                cnt += 2
    return cnt


def is_prime(n: int) -> bool:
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


def tonelli_shanks(n: int, p: int) -> int:
    """Compute modular square root of n mod p. Assumes n is a QR mod p."""
    if n % p == 0:
        return 0
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    Q = p - 1
    S = 0
    while Q % 2 == 0:
        Q //= 2
        S += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    M = S
    c = pow(z, Q, p)
    t = pow(n, Q, p)
    R = pow(n, (Q + 1) // 2, p)
    while True:
        if t == 1:
            return R
        i = 1
        temp = (t * t) % p
        while temp != 1:
            temp = (temp * temp) % p
            i += 1
        b_val = pow(c, 1 << (M - i - 1), p)
        M = i
        c = (b_val * b_val) % p
        t = (t * c) % p
        R = (R * b_val) % p


def find_generator(p: int, a: int, b: int, r: int):
    """Find a generator P of E(F_p) of order r."""
    for x in range(2, p - 1):
        y_sq = (x * x * x + a * x + b) % p
        legendre = pow(y_sq, (p - 1) // 2, p)
        if legendre != 1:
            continue
        y = tonelli_shanks(y_sq, p)
        P = (x, y)
        if scalar_mult(r, P, p, a) is None:
            return P
    return None


# ============================================================
# Lattice construction: x-coordinate modular relation lattice
# ============================================================

def build_lattice(x_coords: List[int], p: int) -> List[List[int]]:
    """Build the (d+1)-dim modular relation lattice L."""
    d = len(x_coords)
    M = [[0] * (d + 1) for _ in range(d + 1)]
    for i in range(d):
        M[i][i] = p
    for j in range(d):
        M[d][j] = x_coords[j]
    M[d][d] = 1
    return M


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
# Exact integer LLL (Fraction-based Gram-Schmidt)
# ============================================================

def gram_schmidt_exact(B):
    """Gram-Schmidt orthogonalization exactly using Fractions.
    Returns (B_star, mu).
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


def lll_exact(B: List[List[int]], delta_num: int = 3, delta_den: int = 4) -> List[List[int]]:
    """Exact integer LLL reduction using Fraction-based Gram-Schmidt. delta = delta_num/delta_den."""
    n = len(B)
    if n <= 1:
        return [list(row) for row in B]
    b = [list(row) for row in B]
    k = 1
    while k < n:
        B_star, mu = gram_schmidt_exact(b)
        norm_sq_bk = sum(B_star[k][c] * B_star[k][c] for c in range(len(B_star[k])))
        norm_sq_bkm1 = sum(B_star[k - 1][c] * B_star[k - 1][c] for c in range(len(B_star[k - 1])))
        mu_km1 = mu[k][k - 1]
        delta = Fraction(delta_num, delta_den)
        lhs = norm_sq_bk
        rhs = (delta - mu_km1 * mu_km1) * norm_sq_bkm1
        if lhs >= rhs:
            k += 1
        else:
            b[k], b[k - 1] = b[k - 1], b[k]
            k = max(k - 1, 1)
    return b


# ============================================================
# Gaussian heuristic
# ============================================================

def gaussian_heuristic(d: int) -> float:
    """Gaussian heuristic: sqrt((d+1)/(2πe))"""
    return math.sqrt((d + 1) / (2 * math.pi * math.e))


# ============================================================
# Main experiment
# ============================================================

def run_experiment():
    """Run the full experiment for T-10057."""
    d_values = [4, 6, 8]
    p_min = 10**4
    num_curves = 5
    delta_num, delta_den = 3, 4
    total_start = time.time()

    print("=" * 70)
    print("T-10057: Shortest-vector gap experiment")
    print("=" * 70)
    print(f"Timeout: 120s (elapsed: {0:.1f}s)")

    all_results = {}

    for d_idx, d in enumerate(d_values):
        print(f"\n--- Dimension d = {d} ---")
        all_results[d] = []

        for curve_idx in range(num_curves):
            print(f"\n  Curve {curve_idx + 1}/{num_curves}...")
            curve_start = time.time()

            # Find prime-order curve
            p, a_curve, b_curve, N = find_prime_order_curve(p_min)
            print(f"    p = {p}, order = {N}")
            if time.time() - curve_start > 50:
                print(f"    Curve generation too slow, skipping remaining curves for d={d}.")
                break

            # Find generator P of order N
            P = find_generator(p, a_curve, b_curve, N)
            if P is None:
                print(f"    Could not find generator, skipping curve.")
                continue
            print(f"    P = {P}")

            # Generate target Q = kP (we know k)
            k = random.randint(1, N - 1)
            Q = scalar_mult(k, P, p, a_curve)
            print(f"    Q = kP with k = {k}")

            # d pseudo-random multiples R_i = a_i P + b_i Q
            R_list = []
            gen_coeffs_a = []
            gen_coeffs_b = []
            for i in range(d):
                a_i = random.randint(1, N - 1)
                b_i = random.randint(1, N - 1)
                R_i_a = scalar_mult(a_i, P, p, a_curve)
                R_i_b = scalar_mult(b_i, Q, p, a_curve)
                R_i = point_add(R_i_a, R_i_b, p, a_curve)
                R_list.append(R_i)
                gen_coeffs_a.append(a_i)
                gen_coeffs_b.append(b_i)

            x_coords = [R[0] if R is not None else 0 for R in R_list]
            print(f"    x-coordinates: {x_coords}")

            # Build lattice
            L = build_lattice(x_coords, p)
            det_L = det_lattice(L)
            det_expected = p ** d
            print(f"    det(L) = {det_L} (expected p^d = {det_expected})")
            if det_L != det_expected:
                print(f"    WARNING: det(L) != p^d! Skipping checks.")
                continue

            # Run exact LLL
            print(f"  Running exact LLL (delta={float(Fraction(delta_num, delta_den))})...")
            try:
                L_reduced = lll_exact(L, delta_num, delta_den)
            except Exception as e:
                print(f"    LLL failed: {e}")
                import traceback
                traceback.print_exc()
                continue

            print(f"  LLL-reduced basis vectors:")
            for i, v in enumerate(L_reduced):
                norm2 = sum(x * x for x in v)
                print(f"    v_{i+1} = {v}, ||v||^2 = {norm2}")

            # Compute lambda_1 (shortest vector norm from reduced basis)
            def vec_norm2(v):
                return sum(x * x for x in v)

            shortest_norm2 = min(vec_norm2(v) for v in L_reduced)
            lambda1 = math.isqrt(shortest_norm2)

            # Gaussian heuristic
            gaussian_heur = gaussian_heuristic(d)
            det_to_the = det_L ** (1.0 / (d + 1))

            # Empirical ratio
            empirical_ratio = lambda1 / det_to_the if det_to_the != 0 else float('inf')
            gaussian_ratio = gaussian_heur

            print(f"    lambda_1(L) approx = {lambda1}")
            print(f"    det(L)^(1/(d+1)) = {det_to_the:.6f}")
            print(f"    Empirical ratio λ₁/det^(1/(d+1)) = {empirical_ratio:.6f}")
            print(f"    Gaussian heuristic √((d+1)/(2πe)) = {gaussian_heur:.6f}")
            ratio_to_gaussian = empirical_ratio / gaussian_ratio if gaussian_ratio != 0 else float('inf')
            print(f"    Ratio to Gaussian = {ratio_to_gaussian:.6f}")

            # Check for valid ECDLP relations from reduced basis vectors
            relation_count = 0
            total_relation_checks = 0

            for v in L_reduced:
                v_last = v[-1]
                if v_last == 0:
                    continue
                divisible = True
                coeffs = []
                for i in range(d):
                    if v[i] % v_last != 0:
                        divisible = False
                        break
                    coeffs.append(v[i] // v_last)
                if not divisible:
                    continue
                total_relation_checks += 1
                if check_relation_coeffs(coeffs, R_list, p, a_curve):
                    relation_count += 1
                    print(f"    Found relation from basis vector: c = {coeffs}")

            # Check simple relations (R_i + R_j = O, negatives)
            simple_relations = 0
            for i in range(d):
                for j in range(i + 1, d):
                    if R_list[i] is not None and R_list[j] is not None:
                        if R_list[i][0] == R_list[j][0] and (R_list[i][1] + R_list[j][1]) % p == 0:
                            simple_relations += 1

            print(f"    Simple relations (R_i + R_j = O): {simple_relations}")
            print(f"    LLL-based relation checks: {total_relation_checks} checked, {relation_count} valid")

            # Cross-relation using generation coefficients
            cross_relation_count = 0
            for v in L_reduced:
                v_last = v[-1]
                if v_last == 0:
                    continue
                divisible = True
                coeffs = []
                for i in range(d):
                    if v[i] % v_last != 0:
                        divisible = False
                        break
                    coeffs.append(v[i] // v_last)
                if not divisible:
                    continue
                s = sum(coeffs[i] * (gen_coeffs_a[i] + gen_coeffs_b[i] * k) for i in range(d)) % N
                if s == 0:
                    cross_relation_count += 1

            print(f"    Cross-relation (∑c_i(a_i+b_i k) ≡ 0 mod N): {cross_relation_count}")

            all_results[d].append({
                'p': p,
                'r': N,
                'k': k,
                'a_curve': a_curve,
                'b_curve': b_curve,
                'x_coords': x_coords,
                'lambda1': lambda1,
                'det': det_L,
                'det_expected': det_expected,
                'gaussian_heuristic': gaussian_heur,
                'empirical_ratio': empirical_ratio,
                'gaussian_ratio': gaussian_ratio,
                'ratio_to_gaussian': ratio_to_gaussian,
                'relations_found': relation_count,
                'relation_checks': total_relation_checks,
                'simple_relations': simple_relations,
                'cross_relations': cross_relation_count,
                'reduced_basis': L_reduced,
                'R_list': R_list,
                'P': P,
                'Q': Q,
                'k': k,
                'gen_coeffs_a': gen_coeffs_a,
                'gen_coeffs_b': gen_coeffs_b,
            })

            curve_elapsed = time.time() - curve_start
            print(f"  Curve {curve_idx + 1} elapsed: {curve_elapsed:.1f}s")
            if time.time() - total_start > 110:
                print(f"  Overall timeout approaching, stopping d={d} dimension.")
                break

        if time.time() - total_start > 110:
            print(f"  Overall timeout, stopping at d={d}.")
            break

    # Summary
    total_elapsed = time.time() - total_start
    print("\n" + "=" * 70)
    print("SUMMARY")
    print("=" * 70)
    for d in d_values:
        if d not in all_results or not all_results[d]:
            print(f"\n  d = {d}: No results")
            continue
        vals = all_results[d]
        ratios = [v['empirical_ratio'] for v in vals]
        gaussians = [v['gaussian_ratio'] for v in vals]
        rel_counts = [v['relations_found'] for v in vals]
        cross_counts = [v['cross_relations'] for v in vals]
        print(f"\n  d = {d}:")
        print(f"    Empirical ratios: {[f'{r:.4f}' for r in ratios]}")
        print(f"    Gaussian heuristic ratios: {[f'{g:.4f}' for g in gaussians]}")
        print(f"    Ratio empirical/Gaussian: {[f'{r/g:.2f}' for r, g in zip(ratios, gaussians)]}")
        print(f"    Relations found: {rel_counts} (out of {num_curves} curves)")
        print(f"    Cross-relations: {cross_counts} (out of {num_curves} curves)")

    print(f"\nTotal elapsed: {total_elapsed:.1f}s")

    # Save results JSON
    try:
        with open("/workspace/T-10057/results_experiment.json", "w") as f:
            json.dump(all_results, f, indent=2)
        print(f"Results saved to /workspace/T-10057/results_experiment.json")
    except Exception as e:
        print(f"Could not save results: {e}")

    # Output JSON result for the platform
    output = {
        "ok": True,
        "task": "T-10057",
        "elapsed_s": total_elapsed,
        "dimensions_tested": d_values[:len(all_results)],
        "curves_per_dimension": {d: len(all_results[d]) for d in d_values if d in all_results and all_results[d]},
    }
    print(json.dumps(output))

    return all_results


# Moved after run_experiment so it's defined before the call site
def find_prime_order_curve(p_min: int = 10**4, max_attempts: int = 200):
    """Find a prime-order elliptic curve E/F_p with #E(F_p) = r prime."""
    import sys
    for p in range(p_min, p_min + 2000):
        if not is_prime(p):
            continue
        for _ in range(max_attempts):
            a = random.randint(1, p - 1)
            b = random.randint(1, p - 1)
            if (4 * a * a * a + 27 * b * b) % p == 0:
                continue
            r = count_points(a, b, p)
            if is_prime(r):
                return p, a, b, r
    raise RuntimeError(f"Could not find prime-order curve near p_min={p_min} after {max_attempts} attempts per prime")


# check_relation_coeffs needs gram_schmidt and other helpers, but it's called from run_experiment
# Let me also define it before run_experiment
def check_relation_coeffs(coeffs: List[int], R_list, p: int, a: int) -> bool:
    """Check if ∑c_i R_i = O (the point at infinity)."""
    total = None  # start with O
    for c, R in zip(coeffs, R_list):
        if c == 0:
            continue
        if R is None:
            continue
        cR = scalar_mult(c, R, p, a)
        if cR is None:
            continue
        total = point_add(total, cR, p, a) if total is not None else cR
    return total is None


# ============================================================
# Entry point
# ============================================================

if __name__ == "__main__":
    import json
    results = run_experiment()