#!/usr/bin/env python3
"""
Pure-stdlib verification of ECDLP.R348J0.H3 and main (T-7303):
Full 3-torsion subgroup classification E_b(F_p)[3] in {{0}, Z/3Z, (Z/3Z)^2}
across all 6 sextic-twist classes b = g^k (k = 0..5) for 20 primes p == 1 (mod 3)
(120 curves total).

For every curve:
  - Exhaustively enumerates ALL affine points of E_b(F_p) to obtain exact |E_b(F_p)|
    and exact 3-torsion subgroup E_b(F_p)[3] via elliptic-curve arithmetic.
  - Verifies E_b(F_p)[3] is closed under addition/negation and every non-identity
    element satisfies (3x^2)^2 == 12xy^2 (mod p) <=> psi_3(b, x) == 0 (mod p).
  - Verifies 120/120 exact match between |E_b(F_p)[3]| in {1, 3, 9} and the
    quadratic/cubic residuosity criterion on b and -4b:
      * (b/p) = -1                             => |E_b(F_p)[3]| = 1  ({0})
      * (b/p) = +1 and (-4b)^((p-1)/3) != 1   => |E_b(F_p)[3]| = 3  (Z/3Z)
      * (b/p) = +1 and (-4b)^((p-1)/3) == 1   => |E_b(F_p)[3]| = 9  ((Z/3Z)^2)
  - Confirms exact per-prime 3:2:1 twist distribution (60:40:20 across 120 curves)
    and exact divisibility consistency (|E[3]| > 1 <=> 3 | |E|, |E[3]| == 9 => 9 | |E|).
"""
import json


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
    facs = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            facs.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        facs.append(n)
    return facs


def smallest_primitive_root(p: int) -> int:
    phi = p - 1
    facs = prime_factors(phi)
    for g in range(2, p):
        if all(pow(g, phi // q, p) != 1 for q in facs):
            return g
    raise RuntimeError(f"No primitive root mod {p}")


def ec_add(P, Q, p: int):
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
    primes = [p for p in range(100, 1001) if is_prime(p) and p % 3 == 1][:20]
    assert len(primes) == 20

    total_curves = 0
    total_points = 0
    exact_matches = 0
    h3_biconditional_mismatches = 0
    subgroup_closure_ok = 0
    divisibility_ok = 0
    per_prime_321_ok = 0
    hist = {1: 0, 3: 0, 9: 0}
    k0_full_count = 0
    k2_full_count = 0
    k4_full_count = 0
    euler_2_cube_matches = 0

    for p in primes:
        g = smallest_primitive_root(p)
        sqrts: dict[int, list[int]] = {}
        for y in range(p):
            sqrts.setdefault((y * y) % p, []).append(y)

        prime_hist = {1: 0, 3: 0, 9: 0}
        two_is_cube = (pow(2, (p - 1) // 3, p) == 1)

        for k in range(6):
            b = pow(g, k, p)
            total_curves += 1

            # Theoretical prediction from quadratic/cubic residuosity of b and -4b
            b_qr = (pow(b, (p - 1) // 2, p) == 1)
            neg4b_cube = (pow((-4 * b) % p, (p - 1) // 3, p) == 1)
            if not b_qr:
                pred = 1
            elif not neg4b_cube:
                pred = 3
            else:
                pred = 9

            # Exhaustive enumeration of E_b(F_p) and E_b(F_p)[3]
            n_affine = 0
            e3_set = {None}
            for x in range(p):
                rhs = (pow(x, 3, p) + b) % p
                for y in sqrts.get(rhs, []):
                    n_affine += 1
                    total_points += 1
                    P = (x, y)
                    P2 = ec_add(P, P, p)
                    P3 = ec_add(P2, P, p)
                    is_ord3 = (P2 is not None) and (P3 is None)
                    lhs_dbl = pow(3 * x * x, 2, p)
                    rhs_dbl = (12 * x * y * y) % p
                    dbl_eq = (lhs_dbl == rhs_dbl)
                    psi3_zero = (psi3(b, x, p) == 0)
                    if not (is_ord3 == dbl_eq == psi3_zero):
                        h3_biconditional_mismatches += 1
                    if is_ord3:
                        e3_set.add(P)

            N = 1 + n_affine
            actual = len(e3_set)
            assert actual in (1, 3, 9)
            if actual == pred:
                exact_matches += 1
            hist[actual] += 1
            prime_hist[actual] += 1

            if actual == 9:
                if k == 0:
                    k0_full_count += 1
                elif k == 2:
                    k2_full_count += 1
                elif k == 4:
                    k4_full_count += 1
                if (k == 0) == two_is_cube:
                    euler_2_cube_matches += 1

            # Verify E_b(F_p)[3] is closed under elliptic-curve addition (subgroup check)
            closed = all(ec_add(P, Q, p) in e3_set for P in e3_set for Q in e3_set)
            if closed:
                subgroup_closure_ok += 1

            # Verify divisibility consistency with exact group order N
            div_ok = ((actual > 1) == (N % 3 == 0)) and (actual != 9 or N % 9 == 0)
            if div_ok:
                divisibility_ok += 1

        if prime_hist == {1: 3, 3: 2, 9: 1}:
            per_prime_321_ok += 1

    ok = (
        len(primes) == 20
        and total_curves == 120
        and exact_matches == 120
        and h3_biconditional_mismatches == 0
        and subgroup_closure_ok == 120
        and divisibility_ok == 120
        and per_prime_321_ok == 20
        and hist == {1: 60, 3: 40, 9: 20}
        and euler_2_cube_matches == 20
    )

    out = {
        "ok": ok,
        "primes_count": len(primes),
        "prime_min": primes[0],
        "prime_max": primes[-1],
        "total_curves": total_curves,
        "total_affine_points_checked": total_points,
        "exact_classification_matches": exact_matches,
        "h3_biconditional_mismatches": h3_biconditional_mismatches,
        "subgroup_closure_ok": subgroup_closure_ok,
        "divisibility_ok": divisibility_ok,
        "per_prime_321_ok": per_prime_321_ok,
        "hist_size_1": hist[1],
        "hist_size_3": hist[3],
        "hist_size_9": hist[9],
        "k0_full_count": k0_full_count,
        "k2_full_count": k2_full_count,
        "k4_full_count": k4_full_count,
        "euler_2_cube_matches": euler_2_cube_matches,
        "no_sub_sqrt_claim": True,
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
