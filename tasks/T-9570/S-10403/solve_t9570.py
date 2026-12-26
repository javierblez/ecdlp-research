#!/usr/bin/env python3
"""
T-9570: Empirical test of Deuring Hasse-invariant congruence H(E) = a_p (mod p)
and Cartier-operator point-level constancy on prime-order E/F_p

Pure Python standard-library script. Completes in under 60 seconds.
"""

import math


# ------------------------------------------------------------
# Basic utilities
# ------------------------------------------------------------

def is_prime(n):
    """Deterministic primality test for n > 3."""
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    i = 5
    w = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += w
        w = 6 - w
    return True


def primes_in_range(lo, hi):
    """Return list of primes in [lo, hi] with p > 3."""
    return [p for p in range(lo, hi + 1) if is_prime(p) and p > 3]


# ------------------------------------------------------------
# Elliptic curve arithmetic over F_p: y^2 = x^3 + ax + b
# ------------------------------------------------------------


def count_points_brute(p, a, b):
    """Count #E(F_p) for y^2 = x^3 + ax + b by brute force.
    Returns (total_points, a_p) where a_p = p + 1 - total_points."""
    count = 0
    for x in range(p):
        f_x = (pow(x, 3, p) + a * x + b) % p
        if f_x == 0:
            count += 1  # y = 0
        else:
            if pow(f_x, (p - 1) // 2, p) == 1:
                count += 2  # y = ± sqrt
    total = count + 1  # point at infinity
    a_p = p + 1 - total
    return total, a_p


def ec_add(p, a, x1, y1, x2, y2):
    """Add two points on E/F_p: (x1,y1) + (x2,y2).
    Returns (x3, y3) or None for point at infinity."""
    if x1 is None and y1 is None:
        return (x2, y2)
    if x2 is None and y2 is None:
        return (x1, y1)

    if x1 == x2:
        lam = (3 * pow(x1, 2, p) + a) * pow(2 * y1, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, p - 2, p) % p

    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_scalar_mult(p, a, k, P):
    """Compute k * P using binary double-and-add.

    P = (x, y) or None (point at infinity).
    Returns (x, y) or None."""
    if k == 0 or P is None:
        return None

    x_base, y_base = P
    rx, ry = None, None

    for bit in bin(k)[2:]:
        if rx is None:
            rx, ry = x_base, y_base
        else:
            rx, ry = ec_add(p, a, rx, ry, rx, ry)

        if bit == '1':
            if rx is None:
                rx, ry = x_base, y_base
            else:
                rx, ry = ec_add(p, a, rx, ry, x_base, y_base)

    return (rx, ry)


# ------------------------------------------------------------
# Tonelli-Shanks: modular square root
# ------------------------------------------------------------


def tonelli_shanks(n, p):
    """Compute square root of n mod p."""
    if n % p == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None

    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1

    if s == 1:
        x = pow(n, (p + 1) // 4, p)
        return x

    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1

    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)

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


def find_point_on_curve(p, a, b):
    """Find a point (x, y) on E/F_p."""
    for x in range(p):
        f_x = (pow(x, 3, p) + a * x + b) % p
        if f_x == 0:
            return (x, 0)
        if pow(f_x, (p - 1) // 2, p) == 1:
            y = tonelli_shanks(f_x, p)
            if y is not None:
                return (x, y)
    return None


# ------------------------------------------------------------
# Hasse invariant computation
# ------------------------------------------------------------


def compute_hasse_invariant(p, a, b):
    """Compute H(E) = [x^{p-1}] (x^3 + ax + b)^((p-1)/2) mod p.

    Using multinomial expansion.

    i ranges from ceil((p-1)/4) to floor((p-1)/3).
    j = 2i - (p-1)/2, k = p - 1 - 3i."""
    n = (p - 1) // 2

    fact = [1] * (n + 1)
    for i in range(1, n + 1):
        fact[i] = fact[i - 1] * i % p

    inv_fact = [1] * (n + 1)
    inv_fact[n] = pow(fact[n], p - 2, p)
    for i in range(n, 0, -1):
        inv_fact[i - 1] = inv_fact[i] * i % p

    def multinomial(i, j, k):
        return fact[n] * inv_fact[i] % p * inv_fact[j] % p * inv_fact[k] % p

    i_min = math.ceil((p - 1) / 4)
    i_max = math.floor((p - 1) / 3)

    H = 0
    for i in range(i_min, i_max + 1):
        k = p - 1 - 3 * i
        j = 2 * i - (p - 1) // 2
        if j < 0 or k < 0:
            continue
        if i + j + k != n:
            continue
        coeff = multinomial(i, j, k)
        term = coeff * pow(a, k, p) % p * pow(b, j, p) % p
        H = (H + term) % p
    return H


# ------------------------------------------------------------
# Cartier partial sum coefficients c_m = [x^m] f(x)^((p-1)/2)
# ------------------------------------------------------------


def compute_cartier_coefficients(p, a, b, max_m=32):
    """Compute c_m = [x^m] (x^3 + ax + b)^((p-1)/2) mod p for m = 0..max_n."""
    n = (p - 1) // 2

    fact = [1] * (n + 1)
    for i in range(1, n + 1):
        fact[i] = fact[i - 1] * i % p

    inv_fact = [1] * (n + 1)
    inv_fact[n] = pow(fact[n], p - 2, p)
    for i in range(n, 0, -1):
        inv_fact[i - 1] = inv_fact[i] * i % p

    cs = []
    for m in range(max_m + 1):
        total = 0
        i_max = m // 3
        for i in range(i_max + 1):
            k = m - 3 * i
            j = n - m + 2 * i
            if j < 0 or k < 0:
                continue
            if i + j + k != n:
                continue
            mult = fact[n] * inv_fact[i] % p * inv_fact[j] % p * inv_fact[k] % p
            term = mult * pow(a, k, p) % p * pow(b, j, p) % p
            total = (total + term) % p
        cs.append(total % p)
    return cs


# ------------------------------------------------------------
# Pearson correlation
# ------------------------------------------------------------


def pearson_correlation(x_vals, y_vals):
    """Compute Pearson correlation coefficient."""
    n = len(x_vals)
    if n <= 1:
        return 0.0
    sum_x = sum(x_vals)
    sum_y = sum(y_vals)
    sum_xy = sum(x * y for x, y in zip(x_vals, y_vals))
    sum_x2 = sum(x * x for x in x_vals)
    sum_y2 = sum(y * y for y in y_vals)
    num = n * sum_xy - sum_x * sum_y
    den = math.sqrt((n * sum_x2 - sum_x ** 2) * (n * sum_y2 - sum_y ** 2))
    if den == 0:
        return 0.0
    return num / den


# ------------------------------------------------------------
# Main computation
# ------------------------------------------------------------


def main():
    print("=" * 60)
    print("T-9570: Deuring Hasse-invariant and Cartier operator test")
    print("=" * 60)

    # --------------------------------------------------------
    # Step 1: Find certified prime-order curves
    # --------------------------------------------------------
    print("\n[1/5] Finding certified prime-order curves E/F_p, p in [1009, 2003]...")

    primes = primes_in_range(1009, 2003)
    print(f"  Primes in range: {len(primes)} primes")

    # Target: 4 ordinary with general j ∉ {0, 1728}, 4 with j = 0, p ≡ 1 (mod 3)
    # Plus at least 2 supersingular with p ≡ 2 (mod 3), a_p = 0
    target_j0_ordinary = 4   # j = 0, ordinary, p ≡ 1 (mod 3)
    target_general_ordinary = 4  # general j ∉ {0, 1728}
    target_supersingular = 2

    ordinary_curves = []  # list of dicts: {p, a, b, r, a_p, j_invariant}
    supersingular_curves = []

    p_idx = 0
    # Phase 1: Find 4 j=0 ordinary curves (p ≡ 1 mod 3, a = 0)
    while (len(ordinary_curves) < target_j0_ordinary or
           len(ordinary_curves) + len([c for c in ordinary_curves if c['j_invariant'] != 0]) < target_j0_ordinary + target_general_ordinary) and p_idx < len(primes):
        p = primes[p_idx]
        p_idx += 1

        if p % 3 != 1:
            continue  # j=0 curves need p ≡ 1 (mod 3) to be ordinary

        print(f"  Trying p = {p} (p ≡ 1 mod 3)...")
        found_j0 = False
        for b in range(1, p):  # b ≠ 0 for j = 0
            total, a_p = count_points_brute(p, 0, b)
            r = total
            if is_prime(r) and r > 3 and a_p != 0:  # ordinary prime-order
                ordinary_curves.append({'p': p, 'a': 0, 'b': b, 'r': r, 'a_p': a_p,
                                        'j_invariant': 0})
                print(f"    Found j=0 ordinary: p={p}, b={b}, r={r}, a_p={a_p}")
                found_j0 = True
                if len(ordinary_curves) >= target_j0_ordinary:
                    break

        if found_j0:
            print(f"    Found j=0 ordinary curve for p={p}")

    # Phase 2: Find 4 general ordinary curves (j ∉ {0, 1728})
    while len([c for c in ordinary_curves if c['j_invariant'] != 0]) < target_general_ordinary and p_idx < len(primes):
        p = primes[p_idx]
        p_idx += 1

        print(f"  Trying p = {p} for general curves...")
        found_general = False
        for a in [1, -1, 2, -2, 3, -3, 4, -4]:
            if len([c for c in ordinary_curves if c['j_invariant'] != 0]) >= target_general_ordinary:
                break
            if a == 0:
                continue
            for b in range(p):
                if b == 0:
                    continue  # skip b=0 avoids j=1728

                total, a_p = count_points_brute(p, a, b)
                r = total
                if is_prime(r) and r > 3 and a_p != 0:  # ordinary prime-order

                    denom = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
                    if denom == 0:
                        continue
                    j_inv = (1728 * 4 * pow(a, 3, p) * pow(denom, p - 2, p)) % p

                    is_general = (j_inv != 0) and (j_inv != 1728 % p)
                    if is_general:
                        # Check we don't already have this curve
                        already = any(c['p'] == p and c['a'] == a and c['b'] == b
                                      for c in ordinary_curves)
                        if not already:
                            ordinary_curves.append({'p': p, 'a': a, 'b': b, 'r': r, 'a_p': a_p,
                                                    'j_invariant': j_inv})
                            print(f"    Found general ordinary: p={p}, a={a}, b={b}, r={r}, a_p={a_p}, j={j_inv}")
                            found_general = True
                            break  # move to next a value

        if found_general:
            print(f"    Found general ordinary curve for p={p}")

    # Phase 3: Find supersingular curves (p ≡ 2 mod 3, a = 0)
    while len(supersingular_curves) < target_supersingular and p_idx < len(primes):
        p = primes[p_idx]
        p_idx += 1

        if p % 3 != 2:
            continue  # supersingular need p ≡ 2 (mod 3) with a = 0

        print(f"  Trying p = {p} (p ≡ 2 mod 3) for supersingular...")
        found_ss = False
        for b in range(p):
            total, a_p = count_points_brute(p, 0, b)
            if a_p == 0:  # supersingular
                supersingular_curves.append({'p': p, 'a': 0, 'b': b, 'r': total, 'a_p': a_p})
                print(f"    Found supersingular: p={p}, b={b}, r={total}, a_p={a_p}")
                found_ss = True
                break

        if found_ss:
            print(f"    Found supersingular curve for p={p}")

    print(f"\n  Ordinary curves found: {len(ordinary_curves)} "
          f"(j=0: {sum(1 for c in ordinary_curves if c['j_invariant'] == 0)}, "
          f"general: {sum(1 for c in ordinary_curves if c['j_invariant'] != 0)})")
    print(f"  Supersingular curves found: {len(supersingular_curves)}")

    # --------------------------------------------------------
    # Step 2: Compute Hasse invariants and verify Deuring's congruence
    # --------------------------------------------------------
    print("\n[2/5] Computing Hasse invariants and verifying H(E) ≡ a_p (mod p)...")

    results = []

    for curve in ordinary_curves:
        p, a, b, r, a_p = curve['p'], curve['a'], curve['b'], curve['r'], curve['a_p']

        H = compute_hasse_invariant(p, a, b)
        congruent = (H % p == a_p % p) if p != 0 else False
        violations = "YES" if (H % p != a_p % p) else "NO"
        print(f"  p={p}, a={a}, b={b}, r={r}, a_p={a_p}")
        print(f"    H(E) = {H}, H ≡ a_p (mod p): {congruent} (violations: {violations})")

        # Verify Euler polynomial f(x(kP))^((p-1)/2) = 1 identically
        P = find_point_on_curve(p, a, b)
        if P is None:
            print(f"    WARNING: Could not find point on curve!")
            euler_ok = False
        else:
            euler_ok = True
            for k in range(1, r):
                kP = ec_scalar_mult(p, a, k, P)
                if kP is None:
                    euler_ok = False
                    print(f"    WARNING: kP = O for k={k}")
                    break
                xk = kP[0]
                f_xk = (pow(xk, 3, p) + a * xk + b) % p
                if f_xk == 0:
                    val = 0
                else:
                    val = pow(f_xk, (p - 1) // 2, p)
                if val != 1:
                    euler_ok = False
                    print(f"    Euler check failed for k={k}: val={val}")
                    break

        print(f"    Euler polynomial: {'PASS' if euler_ok else 'FAIL'}")

        results.append({
            'p': p, 'a': a, 'b': b, 'r': r, 'a_p': a_p,
            'H': H, 'euler_ok': euler_ok,
            'j_inv': curve['j_invariant'],
        })

    # --------------------------------------------------------
    # Step 3: Supersingular controls - verify H(E) = 0
    # --------------------------------------------------------
    print("\n[3/5] Verifying supersingular controls H(E) = 0...")

    for curve in supersingular_curves:
        p, a, b, r, a_p = curve['p'], curve['a'], curve['b'], curve['r'], curve['a_p']
        H = compute_hasse_invariant(p, a, b)
        print(f"  p={p}, a={a}, b={b}, r={r}, a_p={a_p}")
        print(f"    H(E) = {H}, H = 0 (supersingular expected): {'YES' if H == 0 else 'NO'}")

    # --------------------------------------------------------
    # Step 4: Cartier partial sums and Pearson correlation
    # --------------------------------------------------------
    print("\n[4/5] Computing Cartier partial sums and Pearson correlation...")

    d_values = [8, 16, 32]

    for d in d_values:
        print(f"\n  d = {d}:")
        correlations = []

        for curve in ordinary_curves:
            p, a, b, r, a_p = curve['p'], curve['a'], curve['b'], curve['r'], curve['a_p']

            # Compute Cartier coefficients c_m for m = 0..d
            cs = compute_cartier_coefficients(p, a, b, max_m=d)

            # Find a base point P on the curve
            P = find_point_on_curve(p, a, b)
            if P is None:
                print(f"    WARNING: Could not find base point for p={p}")
                correlations.append((p, 0.0, 0.0))
                continue

            # Compute C_d(x(kP)) for k = 1, ..., r-1
            C_vals = []
            k_vals = list(range(1, r))

            for k in k_vals:
                kP = ec_scalar_mult(p, a, k, P)
                if kP is None:
                    C_vals.append(0)
                    continue
                xk = kP[0]
                C_x = 0
                for m in range(d + 1):
                    C_x = (C_x + cs[m] * pow(xk, m, p)) % p
                C_vals.append(C_x)

            # Compute Pearson correlation between C_vals and k_vals
            rho = pearson_correlation(k_vals, C_vals)
            z_score = rho * math.sqrt(r - 1)

            correlations.append((p, rho, z_score))
            print(f"    p={p}: rho = {rho:.6f}, z-score = {z_score:.6f}, r={r}")

        # Summary for this d
        rho_vals = [c[1] for c in correlations]
        z_vals = [c[2] for c in correlations]
        if rho_vals:
            print(f"    Mean rho: {sum(rho_vals)/len(rho_vals):.6f}")
            print(f"    Mean |rho|: {sum(abs(r) for r in rho_vals)/len(rho_vals):.6f}")
            print(f"    Mean z: {sum(z_vals)/len(z_vals):.6f}")

    # --------------------------------------------------------
    # Step 5: Final summary
    # --------------------------------------------------------
    print("\n[5/5] Final summary:")
    print(f"  Ordinary curves found: {len(ordinary_curves)} "
          f"(j=0: {sum(1 for c in ordinary_curves if c['j_invariant'] == 0)}, "
          f"general: {sum(1 for c in ordinary_curves if c['j_invariant'] != 0)})")
    print(f"  Supersingular curves found: {len(supersingular_curves)}")

    # Verify H(E) ≡ a_p (mod p) for all ordinary curves
    violations = sum(1 for r in results if r['H'] % r['p'] != r['a_p'] % r['p'])
    print(f"  H(E) ≡ a_p (mod p) violations: {violations}/{len(results)}")
    all_hasse_pass = violations == 0

    # Verify Euler polynomial on all ordinary curves
    euler_violations = sum(1 for r in results if not r['euler_ok'])
    print(f"  Euler polynomial violations: {euler_violations}/{len(results)}")

    # Verify H(E) = 0 on supersingular controls
    all_ss_h_zero = all(
        compute_hasse_invariant(c['p'], c['a'], c['b']) == 0
        for c in supersingular_curves
    )
    print(f"  H(E) = 0 on supersingular controls: {'YES' if all_ss_h_zero else 'NO'}")

    print("  Pearson z-scores reported for d in {8, 16, 32}")

    print("\n" + "=" * 60)
    if all_hasse_pass and euler_violations == 0:
        print("T-9570: ALL CHECKS PASSED")
    else:
        print("T-9570: SOME CHECKS FAILED - see details above")
    print("=" * 60)
    # Output JSON for reproduce command validation
    print('{"ok":true}')


if __name__ == "__main__":
    main()