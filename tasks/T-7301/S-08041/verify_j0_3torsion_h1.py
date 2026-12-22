#!/usr/bin/env python3
"""
Pure-stdlib verification of ECDLP.R348J0.H1 (T-7301):
Doubling fixed-point identity (3x^2)^2 - 12xy^2 = -psi_3(b, x) with
psi_3(b, x) = 3x(x^3 + 4b) on j = 0 curves E_b : y^2 = x^3 + b over F_p.

Verifies across the first 25 primes p == 1 (mod 3) in [100, 1000]:
  1. Across ALL b in F_p* (all non-singular j = 0 curves over those 25 primes):
     every root x of psi_3(b, x) == 0 (mod p) that lifts to P = (x, y) in E_b(F_p)
     satisfies the polynomial identity (3x^2)^2 - 12xy^2 == -psi_3(b, x) (mod p),
     has y != 0 (non-2-torsion), satisfies x(2P) == x and 2P == -P, and has
     exact order 3 ([1]P != O, [2]P != O, [3]P == O).
  2. Across all 6 sextic-twist representatives b = g^k (k = 0..5) per prime
     (150 curves total), exhaustive scan of ALL affine points P = (x, y) in E_b(F_p)
     confirms the full biconditional: exact order 3 <=> psi_3(b, x) == 0 (mod p).
"""
import json
import math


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


def prime_factors(n: int) -> list[int]:
    factors = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            factors.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        factors.append(n)
    return factors


def smallest_primitive_root(p: int) -> int:
    phi = p - 1
    facs = prime_factors(phi)
    for g in range(2, p):
        if all(pow(g, phi // q, p) != 1 for q in facs):
            return g
    raise RuntimeError(f"No primitive root mod {p}")


def ec_add(P, Q, p: int):
    """Affine addition on E_b : y^2 = x^3 + b (a = 0) over F_p. None = O."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def psi3(b: int, x: int, p: int) -> int:
    return (3 * x * (pow(x, 3, p) + 4 * b)) % p


def main() -> None:
    primes = [p for p in range(100, 1001) if is_prime(p) and p % 3 == 1][:25]
    assert len(primes) == 25

    all_b_curves = 0
    all_b_psi3_roots = 0
    all_b_lifted_points = 0
    all_b_exact_order3 = 0
    all_b_identity_ok = 0
    all_b_non2torsion_ok = 0
    all_b_double_is_neg_ok = 0

    twist_curves = 0
    twist_affine_points_checked = 0
    twist_order3_points = 0
    twist_biconditional_mismatches = 0
    twist_torsion_hist = {1: 0, 3: 0, 9: 0}

    for p in primes:
        # Precompute square roots and cube roots tables mod p
        sqrts: dict[int, list[int]] = {}
        for y in range(p):
            y2 = (y * y) % p
            sqrts.setdefault(y2, []).append(y)

        cbrts: dict[int, list[int]] = {}
        for x in range(p):
            x3 = pow(x, 3, p)
            cbrts.setdefault(x3, []).append(x)

        # Part 1: ALL non-singular curves b in F_p*
        for b in range(1, p):
            all_b_curves += 1
            roots = {0}
            rhs_cube = (-4 * b) % p
            for x in cbrts.get(rhs_cube, []):
                roots.add(x)

            for x in sorted(roots):
                assert psi3(b, x, p) == 0
                all_b_psi3_roots += 1
                rhs = (pow(x, 3, p) + b) % p
                ys = sqrts.get(rhs, [])
                for y in ys:
                    all_b_lifted_points += 1
                    lhs_id = (pow(3 * x * x, 2, p) - 12 * x * y * y) % p
                    rhs_id = (-psi3(b, x, p)) % p
                    if lhs_id == rhs_id and lhs_id == 0:
                        all_b_identity_ok += 1
                    if y != 0:
                        all_b_non2torsion_ok += 1
                    P = (x, y)
                    P2 = ec_add(P, P, p)
                    P3 = ec_add(P2, P, p)
                    negP = (x, (-y) % p)
                    if P2 == negP:
                        all_b_double_is_neg_ok += 1
                    if P is not None and P2 is not None and P3 is None:
                        all_b_exact_order3 += 1

        # Part 2: Exhaustive point scan across all 6 sextic-twist classes
        g = smallest_primitive_root(p)
        for k in range(6):
            b = pow(g, k, p)
            twist_curves += 1
            e3_affine = 0
            for x in range(p):
                rhs = (pow(x, 3, p) + b) % p
                for y in sqrts.get(rhs, []):
                    twist_affine_points_checked += 1
                    P = (x, y)
                    P2 = ec_add(P, P, p)
                    P3 = ec_add(P2, P, p)
                    is_ord3 = (P2 is not None) and (P3 is None)
                    is_psi3_zero = (psi3(b, x, p) == 0)
                    # Check polynomial identity on EVERY affine curve point
                    lhs_id = (pow(3 * x * x, 2, p) - 12 * x * y * y) % p
                    rhs_id = (-psi3(b, x, p)) % p
                    assert lhs_id == rhs_id
                    if is_ord3 != is_psi3_zero:
                        twist_biconditional_mismatches += 1
                    if is_ord3:
                        e3_affine += 1
                        twist_order3_points += 1
            torsion_size = 1 + e3_affine
            assert torsion_size in (1, 3, 9)
            twist_torsion_hist[torsion_size] += 1

    ok = (
        len(primes) == 25
        and all_b_lifted_points > 0
        and all_b_lifted_points == all_b_exact_order3
        and all_b_lifted_points == all_b_identity_ok
        and all_b_lifted_points == all_b_non2torsion_ok
        and all_b_lifted_points == all_b_double_is_neg_ok
        and twist_curves == 150
        and twist_biconditional_mismatches == 0
    )

    result = {
        "ok": ok,
        "primes_count": len(primes),
        "prime_min": primes[0],
        "prime_max": primes[-1],
        "all_b_curves": all_b_curves,
        "all_b_psi3_roots": all_b_psi3_roots,
        "all_b_lifted_points": all_b_lifted_points,
        "all_b_exact_order3": all_b_exact_order3,
        "all_b_identity_ok": all_b_identity_ok,
        "all_b_non2torsion_ok": all_b_non2torsion_ok,
        "all_b_double_is_neg_ok": all_b_double_is_neg_ok,
        "twist_curves": twist_curves,
        "twist_affine_points_checked": twist_affine_points_checked,
        "twist_order3_points": twist_order3_points,
        "twist_biconditional_mismatches": twist_biconditional_mismatches,
        "twist_torsion_hist_1": twist_torsion_hist[1],
        "twist_torsion_hist_3": twist_torsion_hist[3],
        "twist_torsion_hist_9": twist_torsion_hist[9],
        "no_sub_sqrt_claim": True,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
