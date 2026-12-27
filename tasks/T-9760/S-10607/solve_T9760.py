#!/usr/bin/env python3
"""
T-9760: LLL shortest-vector norm of 4-dimensional discrete-log relation lattices
for minimal-x 6-fold orbit representatives on prime-order j = 0 CM curves.
"""

import json
import math
import random
from fractions import Fraction

# Curve parameters from the task
curves = [
    {"id": 1, "p": 4003, "b": 2, "r": 4111, "beta": 822},
    {"id": 2, "p": 8011, "b": 14, "r": 8191, "beta": 7921},
    {"id": 3, "p": 12043, "b": 5, "r": 11827, "beta": 8879},
    {"id": 4, "p": 16069, "b": 2, "r": 15823, "beta": 14117},
]


def elem_mod(a, m):
    """Element mod m, ensuring result in [0, m-1]."""
    return ((a % m) + m) % m


def sqrt_mod_tonelli_shanks(a, p):
    """Compute square root of a modulo p using Tonelli-Shanks algorithm."""
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    
    m_val = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r_val = pow(a, (q + 1) // 2, p)
    
    while True:
        if t == 1:
            return r_val
        i = 1
        temp = (t * t) % p
        while temp != 1:
            temp = (temp * temp) % p
            i += 1
        b = pow(c, 1 << (m_val - i - 1), p)
        m_val = i
        c = (b * b) % p
        t = (t * c) % p
        r_val = (r_val * b) % p


def count_points_brute(p, b):
    """Count points on y^2 = x^3 + b over F_p (including point at infinity)."""
    count = 1
    for x in range(p):
        x3_b = elem_mod(x * x * x + b, p)
        if pow(x3_b, (p - 1) // 2, p) == 1:
            count += 2
    return count


def find_affine_points(p, b):
    """Find all affine points on y^2 = x^3 + b over F_p."""
    points = []
    for x in range(p):
        x3_b = elem_mod(x * x * x + b, p)
        if pow(x3_b, (p - 1) // 2, p) == 1:
            y = sqrt_mod_tonelli_shanks(x3_b, p)
            if y is not None:
                points.append((x, y))
                points.append((x, elem_mod(-y, p)))
    return points


def point_add(P, Q, p, b):
    """Add two points on y^2 = x^3 + b over F_p."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 == y2:
            if y1 == 0:
                return None
            lam = elem_mod(3 * pow(x1, 2, p) * pow(2 * y1, -1, p), p)
        else:
            return None
    else:
        lam = elem_mod((y2 - y1) * pow(x2 - x1, -1, p), p)
    x3 = elem_mod(lam * lam - x1 - x2, p)
    y3 = elem_mod(lam * (x1 - x3) - y1, p)
    return (x3, y3)


def scalar_mult(k, P, p, b):
    """Scalar multiplication k*P using double-and-add."""
    if k == 0:
        return None
    if k < 0:
        k = -k
        P = (P[0], elem_mod(-P[1], p))
    result = None
    addend = P
    while k > 0:
        if k & 1:
            result = point_add(result, addend, p, b)
        addend = point_add(addend, addend, p, b)
        k >>= 1
    return result


def six_fold_orbit(Q, beta, p):
    """Compute the 6-fold orbit: {±Q, ±φ(Q), ±φ²(Q)} where φ(Q)=(beta*x mod p, y)."""
    if Q is None or Q == (None, None):
        return set()
    x, y = Q
    xb1 = elem_mod(beta * x, p)
    xb2 = elem_mod(beta * xb1, p)
    points = set()
    points.add((x, y))
    points.add((x, elem_mod(-y, p)))
    points.add((xb1, y))
    points.add((xb1, elem_mod(-y, p)))
    points.add((xb2, y))
    points.add((xb2, elem_mod(-y, p)))
    return points


def lll_reduce_rows(basis, delta=0.75):
    """LLL reduction using exact Fraction arithmetic."""
    n = len(basis)
    if n <= 1:
        return [list(row) for row in basis]
    m = len(basis[0])
    
    A = [[Fraction(int(basis[i][j])) for j in range(m)] for i in range(n)]
    
    b_star = [[Fraction(0)] * m for _ in range(n)]
    mu = [[Fraction(0)] * n for _ in range(n)]
    
    def compute_gram_schmidt():
        for i in range(n):
            b_star_i = [A[i][k] for k in range(m)]
            for j in range(i):
                norm_sq_bj = sum(b_star[j][k2] ** 2 for k2 in range(m))
                if norm_sq_bj == 0:
                    mu[i][j] = Fraction(0)
                else:
                    mu[i][j] = sum(A[i][k2] * b_star[j][k2] for k2 in range(m)) / norm_sq_bj
                b_star_i = [b_star_i[k2] - mu[i][j] * b_star[j][k2] for k2 in range(m)]
            b_star[i] = b_star_i
    
    compute_gram_schmidt()
    
    def dot(u, v):
        return sum(a * b for a, b in zip(u, v))
    
    k = 1
    while k < n:
        # Size-reduce row k w.r.t. rows 0..k-1
        for j in range(k - 1, -1, -1):
            norm_sq_bj = sum(b_star[j][k2] ** 2 for k2 in range(m))
            if norm_sq_bj != 0:
                mu_kj = dot(A[k], b_star[j]) / norm_sq_bj
                r = round(float(mu_kj))
                if r != 0:
                    for i in range(m):
                        A[k][i] = A[k][i] - r * A[j][i]
                    compute_gram_schmidt()
        
        # Check Lovász condition
        norm_sq_bk = sum(b_star[k][k2] ** 2 for k2 in range(m))
        norm_sq_bk_1 = sum(b_star[k-1][k2] ** 2 for k2 in range(m))
        
        lhs = norm_sq_bk
        rhs = (delta - mu[k][k-1] ** 2) * norm_sq_bk_1
        
        if lhs >= rhs:
            k += 1
        else:
            A[k], A[k-1] = A[k-1], A[k]
            compute_gram_schmidt()
            k = max(k - 1, 1)
    
    result = [[int(A[i][j]) for j in range(m)] for i in range(n)]
    return result


def compute_gamma_I(B_reduced, r):
    """Compute gamma_I = ||b_1||_2 / r^(1/4)"""
    b1 = B_reduced[0]
    norm_b1 = math.sqrt(sum(float(x) ** 2 for x in b1))
    gamma = norm_b1 / (r ** 0.25)
    return gamma, norm_b1


def main():
    all_results = {}
    
    for curve in curves:
        print(f"\n=== Curve E_{curve['id']}: p={curve['p']}, b={curve['b']}, r={curve['r']}, beta={curve['beta']} ===")
        
        p = curve["p"]
        b = curve["b"]
        r = curve["r"]
        beta = curve["beta"]
        
        # Verify curve order
        actual_count = count_points_brute(p, b)
        print(f"  Points counted (including infinity): {actual_count}, expected r: {r}")
        
        # Find all affine points
        affine_points = find_affine_points(p, b)
        print(f"  Affine points found: {len(affine_points)}")
        
        # Build point_to_k mapping
        point_to_k = {P: k for k, P in enumerate(affine_points)}
        
        # Find generator: point with minimal x >= 0, then minimal y in [0, (p-1)/2]
        candidates = []
        for P in affine_points:
            x, y = P
            if y <= (p - 1) // 2:
                candidates.append((P, point_to_k[P]))
        
        candidates.sort(key=lambda item: (item[0][0], item[0][1]))
        
        if not candidates:
            print("  No candidates for generator!")
            continue
        
        P = candidates[0][0]
        kP = point_to_k[P]
        print(f"  Generator P = {P} (index k = {kP} in affine points)")
        
        # Verify r * P = O
        rP = scalar_mult(r, P, p, b)
        print(f"  r * P = {rP}")
        
        # Find 4 points with disjoint 6-fold orbits, y in [0, (p-1)/2]
        selected = []
        seen_orbits = set()
        
        for Q in affine_points:
            x, y = Q
            if y > (p - 1) // 2:
                continue
            if len(selected) >= 4:
                break
            
            orbit = six_fold_orbit(Q, beta, p)
            
            disjoint = True
            for selected_Q in selected:
                selected_orbit = six_fold_orbit(selected_Q, beta, p)
                if orbit & selected_orbit:
                    disjoint = False
                    break
            
            if disjoint:
                selected.append(Q)
                seen_orbits.update(orbit)
        
        if len(selected) < 4:
            print(f"  FAILED: Only found {len(selected)} points with disjoint orbits")
            continue
        
        print(f"  Selected Q points: {selected}")
        
        # Compute discrete logarithms
        d_list = []
        for Q in selected:
            found = False
            for k in range(1, r):
                kP = scalar_mult(k, P, p, b)
                if kP == Q:
                    d_list.append(k)
                    found = True
                    break
            if not found:
                print(f"  WARNING: Could not find discrete log for Q={Q}")
                d_list.append(0)
        
        print(f"  Discrete logs d = {d_list}")
        
        # Form the 4x4 row-basis matrix B of Lambda_I
        d1_inv = pow(d_list[0], -1, r)
        
        B = []
        B.append([r, 0, 0, 0])
        
        for j in range(1, 4):
            row = [elem_mod(-d_list[j] * d1_inv, r), 0, 0, 0]
            row[j] = 1
            B.append(row)
        
        print(f"  Basis matrix B:")
        for row in B:
            print(f"    {row}")
        
        # LLL reduction
        print("  Applying LLL reduction (delta=3/4)...")
        B_reduced = lll_reduce_rows(B, delta=0.75)
        print(f"  Reduced basis:")
        for row in B_reduced:
            print(f"    {row}")
        
        # Verify reduced rows in Lambda_I
        print("  Verifying reduced rows in Lambda_I...")
        all_in_lambda = True
        for i, row in enumerate(B_reduced):
            s = sum(row[j] * d_list[j] for j in range(4)) % r
            status = "OK" if s == 0 else "FAIL"
            if s != 0:
                all_in_lambda = False
            print(f"    Row {i}: sum = {s} mod {r} [{status}]")
        
        if all_in_lambda:
            print("  All reduced rows verified in Lambda_I")
        
        # Compute gamma_I
        gamma_I, norm_b1 = compute_gamma_I(B_reduced, r)
        print(f"  ||b_1||_2 = {norm_b1}")
        print(f"  gamma_I = {gamma_I:.4f}")
        
        # Random trials
        print("  Running 50 random 4-tuple trials (seed 20261226)...")
        random.seed(20261226)
        all_residues = list(range(1, r))
        
        gamma_random = []
        for t in range(50):
            tuple_sample = random.sample(all_residues, 4)
            d_rand = tuple_sample
            
            d1_inv_rand = pow(d_rand[0], -1, r)
            B_rand = []
            B_rand.append([r, 0, 0, 0])
            for j in range(1, 4):
                row = [elem_mod(-d_rand[j] * d1_inv_rand, r), 0, 0, 0]
                row[j] = 1
                B_rand.append(row)
            
            B_rand_red = lll_reduce_rows(B_rand, delta=0.75)
            norm_b1_rand = math.sqrt(sum(float(x) ** 2 for x in B_rand_red[0]))
            gamma_rand_val = norm_b1_rand / (r ** 0.25)
            gamma_random.append(gamma_rand_val)
        
        mu_i = sum(gamma_random) / len(gamma_random)
        variance = sum((g - mu_i) ** 2 for g in gamma_random) / (len(gamma_random) - 1)
        sigma_i = math.sqrt(variance)
        
        z_i = (gamma_I - mu_i) / sigma_i if sigma_i != 0 else 0
        
        print(f"  mu_i (mean) = {mu_i:.4f}")
        print(f"  sigma_i (sample std) = {sigma_i:.4f}")
        print(f"  z_i = {z_i:.4f}")
        
        all_results[curve["id"]] = {
            "P": P,
            "Q_list": selected,
            "d_list": d_list,
            "gamma_I": float(gamma_I),
            "mu_i": float(mu_i),
            "sigma_i": float(sigma_i),
            "z_i": float(z_i),
            "confirmed": z_i <= -3.0,
            "all_in_lambda": all_in_lambda,
        }
    
    # Print summary
    print("\n" + "=" * 60)
    print("SUMMARY")
    print("=" * 60)
    confirmed = 0
    for cid, res in sorted(all_results.items()):
        verdict = "CONFIRMED" if res["z_i"] <= -3.0 else "REFUTED"
        if res["z_i"] <= -3.0:
            confirmed += 1
        print(f"Curve E_{cid}: z_i = {res['z_i']:.4f} -> {verdict}")
        print(f"  gamma_I = {res['gamma_I']:.4f}, mu_i = {res['mu_i']:.4f}, sigma_i = {res['sigma_i']:.4f}")
    
    print(f"\nTotal confirmed (z_i <= -3.0): {confirmed} of 4")
    
    if confirmed >= 3:
        print("HYPOTHESIS SUPPORTED: On at least 3 of 4 curves, z_i <= -3.0")
    else:
        print("HYPOTHESIS REFUTED: Fewer than 3 curves have z_i <= -3.0")
    
    output = {
        "task_id": "T-9760",
        "confirmed": confirmed,
        "verdict": "CONFIRMED" if confirmed >= 3 else "REFUTED",
    }
    print(json.dumps(output))


if __name__ == "__main__":
    main()