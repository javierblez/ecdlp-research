#!/usr/bin/env python3
"""
T-10655: Low-x factor-base 2-decomposition relation density and Semaev S_3
pseudorandomness on prime-order E(F_p)

Pure Python 3 implementation using only stdlib.
"""

import math
import random
import sys
from typing import List, Tuple, Dict, Set, Optional

# Curve parameters: y^2 = x^3 + x + b over F_p
PRIMES = [1009, 1511, 2003, 2503, 3001, 4001]
K_CONTROLS = 40
SEED_BASE = 20260000


def tonelli_shanks(n: int, p: int) -> Optional[int]:
    """Tonelli-Shanks algorithm for sqrt(n) mod p. Returns one root or None if no solution."""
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
    # Find a quadratic non-residue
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
        t2i = (t * t) % p
        while i < M:
            if t2i == 1:
                break
            t2i = (t2i * t2i) % p
            i += 1
        if i == M:
            return None
        b = pow(c, 1 << (M - i - 1), p)
        M = i
        c = (b * b) % p
        t = (t * c) % p
        R = (R * b) % p
    return R


def is_quadratic_residue(n: int, p: int) -> bool:
    """Check if n is a quadratic residue mod p."""
    if n == 0:
        return True
    return pow(n, (p - 1) // 2, p) == 1


def find_minimal_b(p: int) -> Tuple[int, int]:
    """Find minimal b >= 1 such that y^2 = x^3 + x + b has odd prime order r != p."""
    for b in range(1, p):
        # Check discriminant: -16(4 + 27b^2) != 0 mod p
        disc = (-16 * (4 + 27 * b * b)) % p
        if disc == 0:
            continue
        
        # Count points on E(F_p)
        count = 1  # point at infinity
        for x in range(p):
            rhs = (x * x * x + x + b) % p
            if rhs == 0:
                count += 1
            elif is_quadratic_residue(rhs, p):
                count += 2
        
        # Check if count is odd prime and != p
        if count != p and count % 2 == 1:
            # Check if prime
            is_prime = True
            for d in range(3, int(math.sqrt(count)) + 1, 2):
                if count % d == 0:
                    is_prime = False
                    break
            if is_prime:
                return b, count
    raise ValueError(f"No suitable b found for p={p}")


def build_curve_points(p: int, b: int) -> Dict[int, List[int]]:
    """Build map x -> [y1, y2] for all points on curve."""
    points = {}
    for x in range(p):
        rhs = (x * x * x + x + b) % p
        if rhs == 0:
            points[x] = [0]
        elif is_quadratic_residue(rhs, p):
            y = tonelli_shanks(rhs, p)
            if y is not None:
                y2 = (p - y) % p
                if y != y2:
                    points[x] = [y, y2]
                else:
                    points[x] = [y]
    return points


def point_add(p: int, b: int, P1: Optional[Tuple[int, int]], P2: Optional[Tuple[int, int]]) -> Optional[Tuple[int, int]]:
    """Add two points on E(F_p). None represents point at infinity."""
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    
    x1, y1 = P1
    x2, y2 = P2
    
    if x1 == x2 and (y1 + y2) % p == 0:
        return None  # P + (-P) = O
    
    if P1 != P2:
        # Point addition
        dx = (x2 - x1) % p
        dy = (y2 - y1) % p
        # slope = dy/dx
        inv_dx = pow(dx, p - 2, p)
        lam = (dy * inv_dx) % p
    else:
        # Point doubling
        if y1 == 0:
            return None
        # slope = (3x^2 + 1) / (2y)
        num = (3 * x1 * x1 + 1) % p
        den = (2 * y1) % p
        inv_den = pow(den, p - 2, p)
        lam = (num * inv_den) % p
    
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def point_neg(p: int, P: Optional[Tuple[int, int]]) -> Optional[Tuple[int, int]]:
    """Negate a point."""
    if P is None:
        return None
    x, y = P
    return (x, (p - y) % p)


def scalar_mul(p: int, b: int, P: Optional[Tuple[int, int]], k: int) -> Optional[Tuple[int, int]]:
    """Scalar multiplication k*P."""
    result = None
    addend = P
    while k > 0:
        if k & 1:
            result = point_add(p, b, result, addend)
        addend = point_add(p, b, addend, addend)
        k >>= 1
    return result


def build_point_index(p: int, b: int) -> Tuple[Dict[Tuple[int, int], int], List[Optional[Tuple[int, int]]]]:
    """Build point -> index and index -> point mappings for all non-infinity points."""
    points_map = {}
    points_list = [None]  # index 0 is unused, we start from 1
    idx = 1
    for x in range(p):
        rhs = (x * x * x + x + b) % p
        if rhs == 0:
            P = (x, 0)
            points_map[P] = idx
            points_list.append(P)
            idx += 1
        elif is_quadratic_residue(rhs, p):
            y = tonelli_shanks(rhs, p)
            if y is not None:
                y2 = (p - y) % p
                P1 = (x, y)
                P2 = (x, y2)
                points_map[P1] = idx
                points_list.append(P1)
                idx += 1
                if y != y2:
                    points_map[P2] = idx
                    points_list.append(P2)
                    idx += 1
    return points_map, points_list


def compute_N2_bruteforce(p: int, b: int, F_p: List[Tuple[int, int]], 
                           point_to_idx: Dict[Tuple[int, int], int]) -> List[int]:
    """Compute N_2(Q) for all Q in E(F_p) using brute force enumeration."""
    r = len(point_to_idx) + 1  # +1 for point at infinity
    N2 = [0] * (r + 1)  # index 0 unused, 1..r correspond to points
    
    # Enumerate all ordered pairs (P1, P2) in F_p x F_p
    for P1 in F_p:
        for P2 in F_p:
            Q = point_add(p, b, P1, P2)
            if Q is not None:
                idx = point_to_idx[Q]
                N2[idx] += 1
    return N2


def verify_invariants(p: int, b: int, F_p: List[Tuple[int, int]], 
                      N2: List[int], r: int, point_to_idx: Dict[Tuple[int, int], int],
                      points_list: List[Optional[Tuple[int, int]]]) -> Tuple[bool, List[str]]:
    """Verify all algebraic invariants. Returns (success, violations)."""
    violations = []
    M_p = len(F_p)
    
    # 1. M_p is even
    if M_p % 2 != 0:
        violations.append(f"M_p = {M_p} is not even")
    
    # 2. Negation symmetry: N_2(-Q) = N_2(Q)
    for idx in range(1, min(r + 1, len(points_list))):
        Q = points_list[idx]
        if Q is None:
            continue
        Q_neg = point_neg(p, Q)
        if Q_neg is None:
            continue
        idx_neg = point_to_idx[Q_neg]
        if N2[idx] != N2[idx_neg]:
            violations.append(f"Negation symmetry violated for Q={Q}: N2(Q)={N2[idx]}, N2(-Q)={N2[idx_neg]}")
            break  # One is enough
    
    # 3. Parity: N_2(Q) ≡ 1_{[2^{-1} mod r]Q ∈ F_p} (mod 2)
    # Find 2^{-1} mod r
    inv2_mod_r = pow(2, r - 2, r)
    # Build set of F_p dlogs for quick lookup
    F_p_set = set(F_p)
    for idx in range(1, min(r + 1, len(points_list))):
        Q = points_list[idx]
        if Q is None:
            continue
        # Compute [2^{-1} mod r]Q
        Q_half = scalar_mul(p, b, Q, inv2_mod_r)
        in_Fp = 1 if Q_half in F_p_set else 0
        parity_expected = in_Fp % 2
        parity_actual = N2[idx] % 2
        if parity_actual != parity_expected:
            violations.append(f"Parity violated for Q={Q}: N2={N2[idx]} (mod 2)={parity_actual}, expected={parity_expected}")
            break
    
    # 4. Mass conservation: sum_{Q != O} N_2(Q) = M_p(M_p - 1)
    total = sum(N2[1:])
    expected = M_p * (M_p - 1)
    if total != expected:
        violations.append(f"Mass conservation violated: sum N2 = {total}, expected M(M-1) = {expected}")
    
    # 5. Semaev S_3(x1, x2, x3) ≡ 0 mod p for all distinct-x pairs with x(P1) != x(P2)
    for i, P1 in enumerate(F_p):
        for P2 in F_p[i+1:]:
            if P1[0] == P2[0]:
                continue  # same x-coordinate
            Q = point_add(p, b, P1, P2)
            if Q is None:
                continue
            x1, x2, x3 = P1[0], P2[0], Q[0]
            # S_3(x1, x2, x3) = (x1 - x2)^2 x3^2 - 2((x1 + x2)(x1 x2 + 1) + 2b) x3 + (x1 x2 - 1)^2 - 4b(x1 + x2)
            term1 = ((x1 - x2) % p) * ((x1 - x2) % p) % p * (x3 * x3 % p) % p
            term2 = (2 * (((x1 + x2) % p) * ((x1 * x2 + 1) % p) % p + 2 * b) % p * x3) % p
            term3 = ((x1 * x2 - 1) % p) * ((x1 * x2 - 1) % p) % p
            term4 = (4 * b % p * ((x1 + x2) % p)) % p
            S3 = (term1 - term2 + term3 - term4) % p
            if S3 != 0:
                violations.append(f"Semaev S_3 violated for x1={x1}, x2={x2}, x3={x3}: S3={S3}")
                break
        if violations:
            break
    
    return len(violations) == 0, violations


def build_control_factor_base(p: int, b: int, M_p: int, r: int, 
                               point_to_idx: Dict[Tuple[int, int], int],
                               points_list: List[Optional[Tuple[int, int]]],
                               seed: int) -> List[Tuple[int, int]]:
    """Build a matched random negation-closed control factor base of size M_p."""
    rng = random.Random(seed)
    
    # Get all available x-coordinates (excluding x that give point at infinity)
    x_coords = [x for x in range(p) if x in {pt[0] for pt in points_list[1:] if pt is not None}]
    # Actually we need the x-coordinates of points in E(F_p)\{O}
    # There are (r-1)/2 distinct x-coordinates (since each x has 0 or 2 points, and r is odd)
    available_x = []
    for x in range(p):
        rhs = (x * x * x + x + b) % p
        if rhs == 0 or is_quadratic_residue(rhs, p):
            available_x.append(x)
    
    # We need M_p/2 distinct x-coordinates
    assert M_p % 2 == 0, "M_p must be even"
    selected_x = rng.sample(available_x, M_p // 2)
    
    # Build factor base from selected x's (both y-values for each x)
    G = []
    for x in selected_x:
        rhs = (x * x * x + x + b) % p
        if rhs == 0:
            G.append((x, 0))
        else:
            y = tonelli_shanks(rhs, p)
            y2 = (p - y) % p
            G.append((x, y))
            if y != y2:
                G.append((x, y2))
    
    assert len(G) == M_p, f"Control size mismatch: {len(G)} != {M_p}"
    return G


def compute_rho_C2(N2: List[int], r: int) -> Tuple[float, float]:
    """Compute rho and C2 from N2 array."""
    # rho = |{Q != O : N2(Q) > 0}| / (r - 1)
    nonzero_count = sum(1 for v in N2[1:] if v > 0)
    rho = nonzero_count / (r - 1)
    
    # C2 = (r - 1)^{-1} * sum N2(Q)^2
    C2 = sum(v * v for v in N2[1:]) / (r - 1)
    
    return rho, C2


def compute_z_score(val: float, control_vals: List[float]) -> float:
    """Compute z-score with ddof=1 (sample standard deviation)."""
    n = len(control_vals)
    if n < 2:
        return 0.0
    mean = sum(control_vals) / n
    var = sum((x - mean) ** 2 for x in control_vals) / (n - 1)
    if var == 0:
        return 0.0
    std = math.sqrt(var)
    return (val - mean) / std


def stouffer_z(z_scores: List[float]) -> float:
    """Compute Stouffer pooled Z = (sum z_i) / sqrt(k)"""
    k = len(z_scores)
    return sum(z_scores) / math.sqrt(k)


def run_experiment():
    """Run the full experiment for T-10655."""
    print("=" * 70)
    print("T-10655: Low-x factor-base 2-decomposition relation density")
    print("         and Semaev S_3 pseudorandomness on prime-order E(F_p)")
    print("=" * 70)
    
    results = []
    all_violations = []
    
    for p in PRIMES:
        print(f"\n--- Curve p = {p} ---")
        
        # Find minimal b
        b, r = find_minimal_b(p)
        print(f"  Minimal b = {b}, group order r = {r}")
        
        # Verify r is prime and odd
        assert r % 2 == 1, "r must be odd"
        assert r != p, "r must not equal p"
        
        B_p = int(math.floor(2 * math.sqrt(p)))
        print(f"  B_p = floor(2*sqrt({p})) = {B_p}")
        
        # Build curve points
        points_map, points_list = build_point_index(p, b)
        
        # Build low-x factor base F_p
        F_p = []
        for x in range(B_p):
            rhs = (x * x * x + x + b) % p
            if rhs == 0:
                F_p.append((x, 0))
            elif is_quadratic_residue(rhs, p):
                y = tonelli_shanks(rhs, p)
                y2 = (p - y) % p
                F_p.append((x, y))
                if y != y2:
                    F_p.append((x, y2))
        
        M_p = len(F_p)
        print(f"  M_p = |F_p| = {M_p}")
        
        # Verify M_p is even
        if M_p % 2 != 0:
            print(f"  WARNING: M_p = {M_p} is not even!")
        
        # Compute N2 using brute force (correct)
        N2 = compute_N2_bruteforce(p, b, F_p, points_map)
        
        # Verify invariants
        ok, violations = verify_invariants(p, b, F_p, N2, r, points_map, points_list)
        if ok:
            print(f"  All invariants verified: OK")
        else:
            print(f"  INVARIANT VIOLATIONS:")
            for v in violations:
                print(f"    - {v}")
            all_violations.extend(violations)
        
        # Compute rho and C2 for F_p
        rho_F, C2_F = compute_rho_C2(N2, r)
        print(f"  rho(F_p) = {rho_F:.6f}")
        print(f"  C2(F_p)  = {C2_F:.6f}")
        
        # Generate K control factor bases
        control_rhos = []
        control_C2s = []
        for k in range(K_CONTROLS):
            seed = SEED_BASE + p + k * 1000  # Use different seed for each control
            G = build_control_factor_base(p, b, M_p, r, points_map, points_list, seed)
            N2_control = compute_N2_bruteforce(p, b, G, points_map)
            rho_G, C2_G = compute_rho_C2(N2_control, r)
            control_rhos.append(rho_G)
            control_C2s.append(C2_G)
        
        # Compute z-scores
        z_rho = compute_z_score(rho_F, control_rhos)
        z_C2 = compute_z_score(C2_F, control_C2s)
        
        print(f"  z_rho = {z_rho:.4f} (|z| <= 3.0: {abs(z_rho) <= 3.0})")
        print(f"  z_C2  = {z_C2:.4f} (|z| <= 3.0: {abs(z_C2) <= 3.0})")
        
        results.append({
            'p': p,
            'b': b,
            'r': r,
            'B_p': B_p,
            'M_p': M_p,
            'rho': rho_F,
            'C2': C2_F,
            'z_rho': z_rho,
            'z_C2': z_C2,
            'control_rhos': control_rhos,
            'control_C2s': control_C2s,
        })
    
    # Compute pooled Stouffer Z scores
    z_rhos = [res['z_rho'] for res in results]
    z_C2s = [res['z_C2'] for res in results]
    
    Z_rho = stouffer_z(z_rhos)
    Z_C2 = stouffer_z(z_C2s)
    
    print("\n" + "=" * 70)
    print("POOLED STOUFFER SCORES")
    print("=" * 70)
    print(f"  Z_rho = {Z_rho:.4f} (|Z| <= 2.5: {abs(Z_rho) <= 2.5})")
    print(f"  Z_C2  = {Z_C2:.4f} (|Z| <= 2.5: {abs(Z_C2) <= 2.5})")
    
    # Final verdict
    all_invariants_ok = len(all_violations) == 0
    per_curve_ok = all(abs(r['z_rho']) <= 3.0 and abs(r['z_C2']) <= 3.0 for r in results)
    pooled_ok = abs(Z_rho) <= 2.5 and abs(Z_C2) <= 2.5
    
    print("\n" + "=" * 70)
    print("VERDICT")
    print("=" * 70)
    print(f"  Clause (1) All invariants OK: {all_invariants_ok}")
    print(f"  Clause (2) All |z| <= 3.0:    {per_curve_ok}")
    print(f"  Clause (3) Pooled |Z| <= 2.5: {pooled_ok}")
    
    if all_invariants_ok and per_curve_ok and pooled_ok:
        verdict = "SUPPORTED"
    else:
        verdict = "REFUTED"
    
    print(f"\n  Overall: HYPOTHESIS {verdict}")
    
    return {
        'verdict': verdict,
        'results': results,
        'Z_rho': Z_rho,
        'Z_C2': Z_C2,
        'violations': all_violations,
        'all_invariants_ok': all_invariants_ok,
        'per_curve_ok': per_curve_ok,
        'pooled_ok': pooled_ok,
    }


def write_report(results_dict: dict, filename: str = "REPORT.md"):
    """Write a detailed markdown report."""
    with open(filename, 'w') as f:
        f.write("# T-10655 Experiment Report\n\n")
        f.write(f"**Verdict: {results_dict['verdict']}**\n\n")
        
        f.write("## Summary\n\n")
        f.write(f"- All algebraic invariants verified: {results_dict['all_invariants_ok']}\n")
        f.write(f"- All per-curve |z_ρ|, |z_C| ≤ 3.0: {results_dict['per_curve_ok']}\n")
        f.write(f"- Pooled |Z_ρ|, |Z_C| ≤ 2.5: {results_dict['pooled_ok']}\n\n")
        
        f.write(f"- Pooled Z_ρ = {results_dict['Z_rho']:.4f}\n")
        f.write(f"- Pooled Z_C = {results_dict['Z_C2']:.4f}\n\n")
        
        if results_dict['violations']:
            f.write("## Invariant Violations\n\n")
            for v in results_dict['violations']:
                f.write(f"- {v}\n")
            f.write("\n")
        
        f.write("## Per-Curve Results\n\n")
        f.write("| p | b | r | B_p | M_p | ρ(F_p) | C₂(F_p) | z_ρ | z_C |\n")
        f.write("|---|---|---|-----|-----|--------|---------|-----|-----|\n")
        for res in results_dict['results']:
            f.write(f"| {res['p']} | {res['b']} | {res['r']} | {res['B_p']} | {res['M_p']} | {res['rho']:.6f} | {res['C2']:.6f} | {res['z_rho']:.4f} | {res['z_C2']:.4f} |\n")
        
        f.write("\n## Control Statistics\n\n")
        for res in results_dict['results']:
            f.write(f"### p = {res['p']}\n\n")
            f.write(f"- Control ρ: mean = {sum(res['control_rhos'])/len(res['control_rhos']):.6f}, std = {math.sqrt(sum((x - sum(res['control_rhos'])/len(res['control_rhos']))**2 for x in res['control_rhos'])/(len(res['control_rhos'])-1)):.6f}\n")
            f.write(f"- Control C₂: mean = {sum(res['control_C2s'])/len(res['control_C2s']):.6f}, std = {math.sqrt(sum((x - sum(res['control_C2s'])/len(res['control_C2s']))**2 for x in res['control_C2s'])/(len(res['control_C2s'])-1)):.6f}\n\n")


if __name__ == "__main__":
    results = run_experiment()
    write_report(results)
    print("\nReport written to REPORT.md")
    
    # Exit with appropriate code
    if results['verdict'] == "SUPPORTED":
        sys.exit(0)
    else:
        sys.exit(1)