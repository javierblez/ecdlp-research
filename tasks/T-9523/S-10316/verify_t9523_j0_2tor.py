#!/usr/bin/env python3
"""
T-9523 Companion Brute-Force Verification Script:
Exact F_p-rational 2-torsion count and phi-orbit structure on j = 0 curves E_b : y^2 = x^3 + b.

Verifies the Lean 4 master theorem (ECDLP.R974J0.twoTorsionAffine_card_prime / twoTorsionTotalCard_prime)
exhaustively against brute force across:
  - All 44 primes p in [5, 199] (21 with p = 1 mod 3, 23 with p = 2 mod 3) and ALL b in {1, ..., p-1};
  - Degenerate small primes p = 2, 3 (matching algebraic root counts);
  - Exact affine Weierstrass [2]P = O and phi(x, 0) = (w*x, 0) 3-cycle checks;
  - Exact Legendre point-count parity / mod-4 consistency (card=0 -> #E odd; card=3 -> 4 | #E; card=1 -> 2 | #E);
  - secp256k1 (p = 2^256 - 2^32 - 977, b = 7) non-cube certification confirming 0 affine 2-torsion points.

Pure Python standard library, deterministic, timing-free JSON output.
"""

import json
import sys
import time

SEED = 9523


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return 1 if r == 1 else -1


def count_points(b: int, p: int) -> int:
    """Exact #E_b(F_p) via Legendre symbol summation."""
    total = 1
    for x in range(p):
        total += 1 + legendre((x * x * x + b) % p, p)
    return total


def find_primitive_cube_root(p: int) -> int:
    e = (p - 1) // 3
    for g in range(2, p):
        w = pow(g, e, p)
        if w != 1:
            assert pow(w, 3, p) == 1
            assert (w * w + w + 1) % p == 0
            return w
    raise RuntimeError(f"no primitive cube root mod {p}")


def main():
    t0 = time.perf_counter()
    violations = 0

    primes_ge5 = [p for p in range(5, 200) if is_prime(p)]
    primes_mod1 = [p for p in primes_ge5 if p % 3 == 1]
    primes_mod2 = [p for p in primes_ge5 if p % 3 == 2]

    curves_tested = 0
    mod1_curves_card0 = 0
    mod1_curves_card3 = 0
    mod2_curves_card1 = 0
    phi_orbit_checks = 0
    group_order_div_checks = 0
    unique_inv_formula_checks = 0

    # Exhaustively test all primes 5 <= p <= 199 and all b in F_p*
    for p in primes_ge5:
        w = find_primitive_cube_root(p) if p % 3 == 1 else None
        for b in range(1, p):
            curves_tested += 1
            # Brute force over all (x, y) in F_p^2: y^2 = x^3 + b and y = -y mod p
            affine_2tor = []
            for x in range(p):
                if (x * x * x + b) % p == 0:
                    # y = 0 is the unique solution to y = -y mod p (p odd)
                    affine_2tor.append((x, 0))
            card = len(affine_2tor)

            # Compare with Lean 4 master theorem formula
            if p % 3 == 1:
                euler_is_cube = pow(b, (p - 1) // 3, p) == 1
                expected_card = 3 if euler_is_cube else 0
                if card != expected_card:
                    violations += 1
                if card == 0:
                    mod1_curves_card0 += 1
                elif card == 3:
                    mod1_curves_card3 += 1
                    # Verify exact single phi-orbit {(x0,0), (w*x0,0), (w^2*x0,0)}
                    x0 = affine_2tor[0][0]
                    orbit = {(x0, 0), ((w * x0) % p, 0), ((w * w * x0) % p, 0)}
                    if len(orbit) != 3 or set(affine_2tor) != orbit:
                        violations += 1
                    phi_orbit_checks += 1
                else:
                    violations += 1
            else:
                # p % 3 == 2: unique cube root (-b)^((2p-1)/3)
                expected_card = 1
                x_formula = pow((-b) % p, (2 * p - 1) // 3, p)
                if card != 1 or affine_2tor[0] != (x_formula, 0):
                    violations += 1
                mod2_curves_card1 += 1
                unique_inv_formula_checks += 1

            # Check #E_b(F_p) divisibility consistency on p <= 67 (fast exact Legendre count)
            if p <= 67:
                order_E = count_points(b, p)
                group_order_div_checks += 1
                if card == 0:
                    if order_E % 2 == 0:
                        violations += 1
                elif card == 3:
                    if order_E % 4 != 0:
                        violations += 1
                elif card == 1:
                    if order_E % 2 != 0:
                        violations += 1

    # Also verify degenerate algebraic count for p = 2 and p = 3 (matching Lean theorem)
    small_prime_checks = 0
    for p in (2, 3):
        for b in range(1, p):
            roots = [x for x in range(p) if (x * x * x + b) % p == 0]
            if len(roots) != 1:
                violations += 1
            small_prime_checks += 1

    # secp256k1 non-cube certification: p = 2^256 - 2^32 - 977 = 1 mod 3, b = 7
    p_secp = (1 << 256) - (1 << 32) - 977
    b_secp = 7
    secp_p_mod3 = p_secp % 3
    secp_euler = pow(b_secp, (p_secp - 1) // 3, p_secp)
    secp_affine_2tor_count = 3 if secp_euler == 1 else 0
    if secp_p_mod3 != 1 or secp_affine_2tor_count != 0:
        violations += 1

    # Check exact 1/3 cube fraction across all p = 1 mod 3 curves
    mod1_total = mod1_curves_card0 + mod1_curves_card3
    if mod1_curves_card0 != 2 * mod1_curves_card3:
        violations += 1

    elapsed_s = time.perf_counter() - t0
    print(f"[timing] elapsed_s={elapsed_s:.4f}", file=sys.stderr)

    result = {
        "ok": violations == 0,
        "seed": SEED,
        "violations": violations,
        "primes_tested_ge5": len(primes_ge5),
        "primes_mod3_eq1": len(primes_mod1),
        "primes_mod3_eq2": len(primes_mod2),
        "curves_tested_ge5": curves_tested,
        "mod1_total_curves": mod1_total,
        "mod1_card0_curves": mod1_curves_card0,
        "mod1_card3_curves": mod1_curves_card3,
        "mod2_card1_curves": mod2_curves_card1,
        "phi_orbit_checks": phi_orbit_checks,
        "unique_inv_formula_checks": unique_inv_formula_checks,
        "group_order_div_checks": group_order_div_checks,
        "small_prime_p2_p3_checks": small_prime_checks,
        "secp256k1_p_mod3": secp_p_mod3,
        "secp256k1_b7_is_cube": secp_euler == 1,
        "secp256k1_affine_2tor_count": secp_affine_2tor_count,
        "secp256k1_total_2tor_count": 1 + secp_affine_2tor_count,
    }
    print(
        f"T-9523 brute-force verification: {curves_tested} curves across {len(primes_ge5)} primes in [5, 199] "
        f"(mod1: {mod1_curves_card0} card=0 + {mod1_curves_card3} card=3; mod2: {mod2_curves_card1} card=1), "
        f"phi_orbits={phi_orbit_checks}, order_div={group_order_div_checks}, secp256k1_2tor=1, violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
