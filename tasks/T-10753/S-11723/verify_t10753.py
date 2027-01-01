#!/usr/bin/env python3
"""
Verification script for T-10753: Lutz-filtration r-torsion p-adic defect,
differential perturbation law, and orbit pseudorandomness on prime-order E(F_p).

Six curves: (p, b_p, r_p) in
  (1009, 14, 1013), (1511, 22, 1571), (2003, 20, 2083),
  (2503, 97, 2477), (3001, 31, 3067), (4001, 27, 4019)

All arithmetic over Z/p^2Z using complete Renes-Costello-Batina (RCB-2016)
projective addition formulas (Algorithm 1).
"""

import sys
import math
import random
from typing import List, Tuple, Optional

# Curve parameters: (p, b, r) where r = |E(F_p)| is prime and r != p
CURVES = [
    (1009, 14, 1013),
    (1511, 22, 1571),
    (2003, 20, 2083),
    (2503, 97, 2477),
    (3001, 31, 3067),
    (4001, 27, 4019),
]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def tonelli_shanks(n: int, p: int) -> Optional[int]:
    """Tonelli-Shanks algorithm for square root modulo prime p."""
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tt = 1, (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def curve_eq_y2(x: int, a: int, b: int, mod: int) -> int:
    """Compute y^2 = x^3 + a*x + b mod mod."""
    return (x * x * x + a * x + b) % mod


def count_points_and_min_gen(p: int, a: int, b: int) -> Tuple[int, Tuple[int, int]]:
    """Exact Legendre point count and minimal-x, minimal-y generator."""
    sq = {}
    for y in range(1, (p - 1) // 2 + 1):
        sq[(y * y) % p] = y
    cnt = 1
    gen = None
    for x in range(p):
        rhs = curve_eq_y2(x, a, b, p)
        if rhs == 0:
            cnt += 1
            if gen is None:
                gen = (x, 0)
        elif rhs in sq:
            cnt += 2
            if gen is None:
                gen = (x, sq[rhs])
    return cnt, gen


def ec_add_fp(P: Optional[Tuple[int, int]], Q: Optional[Tuple[int, int]], a: int, p: int) -> Optional[Tuple[int, int]]:
    """Affine addition over F_p."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def rcb_add(P: Tuple[int, int, int], Q: Tuple[int, int, int], a: int, b3: int, mod: int) -> Tuple[int, int, int]:
    """
    Renes-Costello-Batina (2016) Algorithm 1 complete projective addition mod `mod`.
    Projective coordinates (X:Y:Z) with x = X/Z, y = Y/Z.
    Curve: Y^2 Z = X^3 + a X Z^2 + b Z^3.
    b3 = 3*b mod mod.
    """
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    t0 = (X1 * X2) % mod
    t1 = (Y1 * Y2) % mod
    t2 = (Z1 * Z2) % mod
    t3 = ((X1 + Y1) * (X2 + Y2) - (t0 + t1)) % mod
    t4 = ((X1 + Z1) * (X2 + Z2) - (t0 + t2)) % mod
    t5 = ((Y1 + Z1) * (Y2 + Z2) - (t1 + t2)) % mod
    Z3 = (a * t4 + b3 * t2) % mod
    X3 = (t1 - Z3) % mod
    Z3 = (t1 + Z3) % mod
    Y3 = (X3 * Z3) % mod
    t1 = (3 * t0) % mod
    t2 = (a * t2) % mod
    t4 = (b3 * t4) % mod
    t1 = (t1 + t2) % mod
    t2 = (a * (t0 - t2)) % mod
    t4 = (t4 + t2) % mod
    Y3 = (Y3 + t1 * t4) % mod
    X3 = (t3 * X3 - t5 * t4) % mod
    Z3 = (t5 * Z3 + t3 * t1) % mod
    return (X3, Y3, Z3)


def rcb_mul(k: int, P: Tuple[int, int, int], a: int, b3: int, mod: int) -> Tuple[int, int, int]:
    """Exact unreduced projective scalar multiplication via RCB-2016."""
    R = (0, 1, 0)  # Identity
    Q = P
    while k > 0:
        if k & 1:
            R = rcb_add(R, Q, a, b3, mod)
        Q = rcb_add(Q, Q, a, b3, mod)
        k >>= 1
    return R


def on_curve_proj(P: Tuple[int, int, int], a: int, b: int, mod: int) -> bool:
    """Check if projective point lies on curve Y^2 Z = X^3 + a X Z^2 + b Z^3."""
    X, Y, Z = P
    lhs = (Y * Y * Z) % mod
    rhs = (X * X * X + a * X * Z * Z + b * Z * Z * Z) % mod
    return lhs == rhs


def minimal_hensel_lift(x: int, y: int, a: int, b: int, p: int) -> Tuple[int, int, int]:
    """
    Minimal Hensel lift (x_tilde : y_tilde : 1) mod p^2:
      x_tilde = x, y_tilde = (y + t*p) mod p^2 where
      2*y*t == (x^3 + a*x + b - y^2) / p (mod p).
    """
    num = x * x * x + a * x + b - y * y
    assert num % p == 0
    q = (num // p) % p
    t = (q * pow((2 * y) % p, -1, p)) % p
    p2 = p * p
    return (x, (y + t * p) % p2, 1)


def compute_lambda_r(Q_lift: Tuple[int, int, int], p: int, b: int, r: int, a: int, b3: int, p2: int) -> int:
    """
    Compute λ_r(Q) = (-X([r]Q̃) / Y([r]Q̃) mod p^2) / p ∈ F_p
    where Q_lift is the minimal Hensel lift of Q.
    """
    # Compute [r]Q̃ over Z/p^2Z using RCB
    R = rcb_mul(r, Q_lift, a, b3, p2)
    X, Y, Z = R

    # Verify kernel of reduction: X ≡ 0, Z ≡ 0 (mod p), Y ≢ 0 (mod p)
    if X % p != 0 or Z % p != 0 or Y % p == 0:
        raise ValueError(f"Point not in kernel of reduction: X={X}, Y={Y}, Z={Z} mod p={p}")

    # λ_r = (-X * Y^{-1} mod p^2) / p
    inv_Y = pow(Y, -1, p2)
    t = (-X * inv_Y) % p2
    lambda_r = (t // p) % p
    return lambda_r


def compute_lambda_r_perturbed(Q_affine: Tuple[int, int], u: int, p: int, b: int, r: int, a: int, b3: int, p2: int) -> int:
    """
    Compute λ_r(Q̃_u) where Q̃_u = (x0 + u*p, ỹ_u) is the perturbed Hensel lift.
    """
    x0, y0 = Q_affine

    # Perturbed x-coordinate
    x_u = (x0 + u * p) % p2

    # Compute y-coordinate on the curve mod p^2 with y ≡ y0 (mod p)
    # Using Hensel lift formula for the perturbed x
    num = x_u * x_u * x_u + a * x_u + b - y0 * y0
    assert num % p == 0
    q = (num // p) % p
    t = (q * pow((2 * y0) % p, -1, p)) % p
    y_u = (y0 + t * p) % p2

    Q_tilde_u = (x_u, y_u, 1)

    # Compute [r]Q̃_u over Z/p^2Z
    R = rcb_mul(r, Q_tilde_u, a, b3, p2)
    X, Y, Z = R

    if X % p != 0 or Z % p != 0 or Y % p == 0:
        raise ValueError(f"Perturbed point not in kernel: X={X}, Y={Y}, Z={Z} mod p={p}")

    inv_Y = pow(Y, -1, p2)
    t = (-X * inv_Y) % p2
    lambda_r_u = (t // p) % p

    return lambda_r_u


def compute_correlations(values: List[int], p: int) -> Tuple[float, float]:
    """Compute C1 (lag-1 autocorrelation) and C_lin (linear scalar-index correlation)."""
    n = len(values)
    if n < 2:
        return 0.0, 0.0

    # Convert to balanced residues in [-(p-1)/2, (p-1)/2]
    half = (p - 1) // 2
    v = []
    for x in values:
        x_mod = x % p
        if x_mod > half:
            x_mod -= p
        v.append(x_mod)

    # C1: lag-1 autocorrelation
    sum_v2 = sum(x * x for x in v)
    if sum_v2 == 0:
        C1 = 0.0
    else:
        sum_v_vnext = sum(v[i] * v[i + 1] for i in range(n - 1))
        C1 = sum_v_vnext / sum_v2

    # C_lin: linear scalar-index correlation
    k_vals = [i + 1 for i in range(n)]
    k_mean = sum(k_vals) / n
    v_mean = sum(v) / n

    sum_k2 = sum((k - k_mean) ** 2 for k in k_vals)
    sum_v2_centered = sum((x - v_mean) ** 2 for x in v)
    sum_kv = sum((k_vals[i] - k_mean) * (v[i] - v_mean) for i in range(n))

    if sum_k2 == 0 or sum_v2_centered == 0:
        C_lin = 0.0
    else:
        C_lin = sum_kv / math.sqrt(sum_k2 * sum_v2_centered)

    return C1, C_lin


def generate_random_controls(p: int, r: int, seed: int, M: int = 40) -> List[List[int]]:
    """Generate M matched odd-antisymmetric uniform random maps f: {1,...,r-1} -> F_p."""
    random.seed(seed)
    controls = []
    for _ in range(M):
        f = [0] * (r - 1)
        # Generate for k=1 to (r-1)/2, then set f(r-k) = -f(k)
        for k in range(1, (r + 1) // 2):
            val = random.randrange(p)
            f[k - 1] = val
            f[r - 1 - k] = (-val) % p
        controls.append(f)
    return controls


def z_score(observed: float, control_values: List[float]) -> float:
    """Compute z-score of observed value against control distribution."""
    mean_c = sum(control_values) / len(control_values)
    std_c = math.sqrt(sum((x - mean_c) ** 2 for x in control_values) / len(control_values))
    if std_c == 0:
        return 0.0
    return (observed - mean_c) / std_c


def stouffer_pool(z_scores: List[float]) -> float:
    """Stouffer's method for pooling z-scores."""
    return sum(z_scores) / math.sqrt(len(z_scores))


def verify_curve(p: int, b: int, r: int) -> dict:
    """Verify all properties for a single curve."""
    print(f"\n{'='*60}")
    print(f"Verifying curve: p={p}, b={b}, r={r}")
    print(f"{'='*60}")

    a = 1
    p2 = p * p
    b3 = (3 * b) % p2

    results = {
        'p': p, 'b': b, 'r': r,
        'base_point': None,
        'odd_symmetry_violations': 0,
        'zero_sum': None,
        'zero_sum_ok': False,
        'perturbation_violations': 0,
        'perturbation_tests': 0,
        'lambda_values': [],
        'C1': None, 'C_lin': None,
        'z_C1': None, 'z_C_lin': None,
        'control_C1': [], 'control_C_lin': [],
    }

    # Find base point
    cnt, gen = count_points_and_min_gen(p, a, b)
    if cnt != r or gen is None or gen[1] == 0:
        raise ValueError(f"Curve certification failed: count={cnt}, gen={gen}")
    xP, yP = gen
    results['base_point'] = (xP, yP)
    print(f"Base point P: ({xP}, {yP})")

    # Verify order
    P_aff = (xP, yP)
    cur = P_aff
    for _ in range(1, r):
        cur = ec_add_fp(cur, P_aff, a, p)
    if cur is not None:
        raise ValueError(f"Base point order is not r")
    print(f"Verified: order of P is {r}")

    # Generate all points Q = [k]P for k = 1..r-1 and compute λ_r
    lambda_vals = {}
    cur_fp = None
    for k in range(1, r):
        cur_fp = ec_add_fp(cur_fp, P_aff, a, p)
        xk, yk = cur_fp

        # Minimal Hensel lift
        Q_lift = minimal_hensel_lift(xk, yk, a, b, p)

        # Compute λ_r
        lam = compute_lambda_r(Q_lift, p, b, r, a, b3, p2)
        lambda_vals[k] = lam

    results['lambda_values'] = [lambda_vals[k] for k in range(1, r)]

    # Verify odd symmetry: λ_r(-Q) ≡ -λ_r(Q) (mod p)
    # -Q corresponds to k' = r - k
    odd_violations = 0
    for k in range(1, r):
        k_neg = r - k
        lam_k = lambda_vals[k]
        lam_neg = lambda_vals[k_neg]
        if (lam_k + lam_neg) % p != 0:
            odd_violations += 1
            print(f"  Odd symmetry violation: k={k}, λ={lam_k}, -k={k_neg}, λ(-k)={lam_neg}")
    results['odd_symmetry_violations'] = odd_violations
    print(f"Odd symmetry violations: {odd_violations}")

    # Verify zero-sum law: Σ λ_r([k]P) ≡ 0 (mod p)
    zero_sum = sum(lambda_vals.values()) % p
    results['zero_sum'] = zero_sum
    results['zero_sum_ok'] = (zero_sum == 0)
    print(f"Zero sum: {zero_sum} ({'OK' if zero_sum == 0 else 'VIOLATION'})")

    # Verify perturbation law: λ_r(Q̃_u) - λ_r(Q̃) ≡ r*u*(2*y0)^{-1} (mod p)
    # Test with u in {1, 3, 7} for at least 20 distinct points
    perturbation_violations = 0
    perturbation_tests = 0
    test_ks = list(range(1, min(21, r)))  # First 20 points
    us = [1, 3, 7]

    # Need to regenerate points to get coordinates
    cur_fp = None
    points = []
    for k in range(1, r):
        cur_fp = ec_add_fp(cur_fp, P_aff, a, p)
        points.append((k, cur_fp))

    for k in test_ks:
        _, (x0, y0) = points[k-1]
        lam_base = lambda_vals[k]

        for u in us:
            lam_pert = compute_lambda_r_perturbed((x0, y0), u, p, b, r, a, b3, p2)
            # Expected: r * u * (2*y0)^{-1} mod p
            expected = (r * u * pow(2 * y0 % p, -1, p)) % p
            actual = (lam_pert - lam_base) % p

            if actual != expected:
                perturbation_violations += 1
                print(f"  Perturbation violation: k={k}, u={u}, λ_base={lam_base}, λ_pert={lam_pert}, expected_diff={expected}, actual_diff={actual}")
            perturbation_tests += 1

    results['perturbation_violations'] = perturbation_violations
    results['perturbation_tests'] = perturbation_tests
    print(f"Perturbation tests: {perturbation_tests}, violations: {perturbation_violations}")

    # Compute correlations for the orbit sequence
    orbit_values = [lambda_vals[k] for k in range(1, r)]
    C1, C_lin = compute_correlations(orbit_values, p)
    results['C1'] = C1
    results['C_lin'] = C_lin
    print(f"C1 = {C1:.6f}, C_lin = {C_lin:.6f}")

    # Generate random controls
    seed = 20260800 + p
    controls = generate_random_controls(p, r, seed, M=40)

    control_C1 = []
    control_C_lin = []
    for ctrl in controls:
        c1, clin = compute_correlations(ctrl, p)
        control_C1.append(c1)
        control_C_lin.append(clin)

    results['control_C1'] = control_C1
    results['control_C_lin'] = control_C_lin

    z_C1 = z_score(C1, control_C1)
    z_C_lin = z_score(C_lin, control_C_lin)
    results['z_C1'] = z_C1
    results['z_C_lin'] = z_C_lin
    print(f"z(C1) = {z_C1:.4f}, z(C_lin) = {z_C_lin:.4f}")

    return results


def main():
    all_results = []
    total_odd_violations = 0
    total_zero_sum_violations = 0
    total_pert_violations = 0
    total_pert_tests = 0
    all_z_C1 = []
    all_z_C_lin = []

    for p, b, r in CURVES:
        try:
            res = verify_curve(p, b, r)
            all_results.append(res)

            total_odd_violations += res['odd_symmetry_violations']
            if not res['zero_sum_ok']:
                total_zero_sum_violations += 1
            total_pert_violations += res['perturbation_violations']
            total_pert_tests += res['perturbation_tests']
            all_z_C1.append(res['z_C1'])
            all_z_C_lin.append(res['z_C_lin'])
        except Exception as e:
            print(f"ERROR on curve p={p}, b={b}, r={r}: {e}")
            import traceback
            traceback.print_exc()
            return 1

    # Summary
    print(f"\n{'='*60}")
    print("SUMMARY")
    print(f"{'='*60}")
    print(f"Total odd symmetry violations: {total_odd_violations}")
    print(f"Total zero-sum violations: {total_zero_sum_violations}")
    print(f"Total perturbation violations: {total_pert_violations} / {total_pert_tests}")

    print("\nPer-curve z-scores:")
    for res in all_results:
        p = res['p']
        z1 = res['z_C1']
        zlin = res['z_C_lin']
        print(f"  p={p}: z(C1)={z1:.4f}, z(C_lin)={zlin:.4f}, |z|<=3.0: {abs(z1)<=3.0 and abs(zlin)<=3.0}")

    # Pooled Stouffer statistics
    Z_pool_C1 = stouffer_pool(all_z_C1)
    Z_pool_C_lin = stouffer_pool(all_z_C_lin)
    print(f"\nPooled Stouffer Z(C1) = {Z_pool_C1:.4f} (|Z| <= 2.5: {abs(Z_pool_C1) <= 2.5})")
    print(f"Pooled Stouffer Z(C_lin) = {Z_pool_C_lin:.4f} (|Z| <= 2.5: {abs(Z_pool_C_lin) <= 2.5})")

    # Overall verdict
    all_z_ok = all(abs(z) <= 3.0 for z in all_z_C1 + all_z_C_lin)
    pool_ok = abs(Z_pool_C1) <= 2.5 and abs(Z_pool_C_lin) <= 2.5
    sym_ok = total_odd_violations == 0
    zero_ok = total_zero_sum_violations == 0
    pert_ok = total_pert_violations == 0

    print(f"\nAll checks:")
    print(f"  Odd symmetry: {'PASS' if sym_ok else 'FAIL'}")
    print(f"  Zero-sum: {'PASS' if zero_ok else 'FAIL'}")
    print(f"  Perturbation law: {'PASS' if pert_ok else 'FAIL'} ({total_pert_tests} tests)")
    print(f"  Per-curve |z| <= 3.0: {'PASS' if all_z_ok else 'FAIL'}")
    print(f"  Pooled |Z| <= 2.5: {'PASS' if pool_ok else 'FAIL'}")

    overall = sym_ok and zero_ok and pert_ok and all_z_ok and pool_ok
    print(f"\nOverall: {'SUPPORTED' if overall else 'REFUTED'}")

    # Write report
    with open('REPORT.md', 'w') as f:
        f.write("# T-10753 Verification Report\n\n")
        f.write("**Task:** Lutz-filtration $r$-torsion $p$-adic defect, differential perturbation law, and orbit pseudorandomness on prime-order $E(\\mathbb{F}_p)$\n\n")
        f.write("**Curves tested:** 6\n\n")
        f.write("## Summary\n\n")
        f.write(f"- Odd symmetry violations: {total_odd_violations}\n")
        f.write(f"- Zero-sum violations: {total_zero_sum_violations}\n")
        f.write(f"- Perturbation law violations: {total_pert_violations} / {total_pert_tests}\n")
        f.write(f"- All per-curve |z| \u2264 3.0: {'Yes' if all_z_ok else 'No'}\n")
        f.write(f"- Pooled |Z| \u2264 2.5: {'Yes' if pool_ok else 'No'}\n")
        f.write(f"- **Overall outcome: {'SUPPORTED' if overall else 'REFUTED'}**\n\n")

        f.write("## Per-Curve Results\n\n")
        for res in all_results:
            f.write(f"### Curve p={res['p']}, b={res['b']}, r={res['r']}\n\n")
            f.write(f"- Base point: {res['base_point']}\n")
            f.write(f"- Odd symmetry violations: {res['odd_symmetry_violations']}\n")
            f.write(f"- Zero sum: {res['zero_sum']} ({'OK' if res['zero_sum_ok'] else 'VIOLATION'})\n")
            f.write(f"- Perturbation violations: {res['perturbation_violations']} / {res['perturbation_tests']}\n")
            f.write(f"- C1 = {res['C1']:.6f}, z(C1) = {res['z_C1']:.4f}\n")
            f.write(f"- C_lin = {res['C_lin']:.6f}, z(C_lin) = {res['z_C_lin']:.4f}\n")
            f.write(f"- |z| \u2264 3.0: {abs(res['z_C1']) <= 3.0 and abs(res['z_C_lin']) <= 3.0}\n\n")

        f.write("## Pooled Statistics\n\n")
        f.write(f"- Z_pool(C1) = {Z_pool_C1:.4f}\n")
        f.write(f"- Z_pool(C_lin) = {Z_pool_C_lin:.4f}\n")
        f.write(f"- |Z_pool| \u2264 2.5: {pool_ok}\n\n")

        f.write("## Verification Command\n\n")
        f.write("```bash\npython3 verify_t10753.py\n```\n")

    return 0 if overall else 1


if __name__ == '__main__':
    sys.exit(main())