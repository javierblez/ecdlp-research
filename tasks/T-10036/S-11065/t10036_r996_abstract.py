#!/usr/bin/env python3
"""T-10036 deterministic verification harness.

Concrete finite-field checks supporting the Lean module ECDLP.R996.Abstract:

  * For primes r > 3 with r == 1 (mod 6), X^2 + X + 1 has exactly two roots in
    F_r, each a primitive cube root of unity (m != 1, m^3 = 1, order 3).
  * For primes r > 3 with r == 5 (mod 6), X^2 + X + 1 has no root in F_r.
  * The companion matrix [[0,-1],[1,-1]] over F_r has characteristic polynomial
    X^2 + X + 1 and is not scalar for every tested prime r > 3.
  * Exhaustively over all 2x2 matrices over F_r for small primes r, all
    matrices with charpoly X^2 + X + 1 are non-scalar, and their count matches
    q(q+1) (split case) or q(q-1) (inert case).
  * Over F_r (r > 3), no polynomial (aX+b)^2 equals X^2 + X + 1; the boundary
    r = 3 does have the square (X - 1)^2 = X^2 + X + 1.
  * The boundary r = 3 admits a scalar 2x2 matrix of charpoly X^2 + X + 1,
    while no r > 3 does.

Pure standard library, deterministic, prints a final scalar-key JSON line
ECDLP_RESULT_JSON: {...}.
"""
import json


def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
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


def primes_upto(bound):
    return [n for n in range(2, bound + 1) if is_prime(n)]


def roots_x2_x_1(r):
    return [m for m in range(r) if (m * m + m + 1) % r == 0]


def charpoly_coeffs(a, b, c, d, r):
    """Return (x^2 coeff, x coeff, constant) of charpoly of [[a,b],[c,d]]."""
    # det(tI - A) = (t-a)(t-d) - (-b)(-c) = t^2 - (a+d)t + (ad-bc)
    return (1 % r, (-(a + d)) % r, (a * d - b * c) % r)


def main():
    bound = 1000
    ps = primes_upto(bound)
    p_r1 = [p for p in ps if p > 3 and p % 6 == 1]
    p_r5 = [p for p in ps if p > 3 and p % 6 == 5]

    # 1. Split primes: exactly two roots, both primitive cube roots of unity.
    all_roots_order3_ok = True
    for r in p_r1:
        rs = roots_x2_x_1(r)
        if len(rs) != 2:
            all_roots_order3_ok = False
        for m in rs:
            if m == 0 or m == 1:
                all_roots_order3_ok = False
            if pow(m, 3, r) != 1 or (m * m + m + 1) % r != 0:
                all_roots_order3_ok = False
            # exact multiplicative order 3
            if pow(m, 1, r) == 1:
                all_roots_order3_ok = False

    # 2. Inert primes: no root of X^2 + X + 1.
    all_r5mod6_no_root_ok = True
    for r in p_r5:
        if roots_x2_x_1(r):
            all_r5mod6_no_root_ok = False

    # 3. Companion matrices over primes r > 3.
    all_companion_non_scalar_ok = True
    for r in [p for p in ps if p > 3]:
        A = (0, (-1) % r, 1 % r, (-1) % r)  # [[0,-1],[1,-1]]
        a, b, c, d = A
        coeffs = charpoly_coeffs(a, b, c, d, r)
        if coeffs != (1 % r, 1 % r, 1 % r):
            all_companion_non_scalar_ok = False
        for x in range(r):
            # scalar matrix x*I has entries (x, 0, 0, x)
            if (a, b, c, d) == (x, 0, 0, x):
                all_companion_non_scalar_ok = False

    # 4. Exhaustive 2x2 matrix enumeration for small primes.
    small_primes = [5, 7, 11, 13]
    all_bruteforce_matrices_non_scalar_ok = True
    bruteforce_matrix_count_ok = True
    total_matrices_checked = 0
    for r in small_primes:
        total = 0
        scalar_count = 0
        target = (1 % r, 1 % r, 1 % r)
        for a in range(r):
            for b in range(r):
                for c in range(r):
                    for d in range(r):
                        if charpoly_coeffs(a, b, c, d, r) == target:
                            total += 1
                            if b == 0 and c == 0 and a == d:
                                scalar_count += 1
                            if a == d and b == 0 and c == 0:
                                all_bruteforce_matrices_non_scalar_ok = False
        expected = r * (r + 1) if r % 6 == 1 else r * (r - 1)
        if total != expected or scalar_count != 0:
            bruteforce_matrix_count_ok = False
        total_matrices_checked += total
        print(
            f"r={r:2d} mod6={r % 6} matrices_with_x2+x+1={total:3d} "
            f"expected={expected:3d} scalar={scalar_count} "
            f"roots={roots_x2_x_1(r)}"
        )

    # 5. Polynomial squares: (aX+b)^2 = a^2 X^2 + 2ab X + b^2.
    all_linear_polys_not_square_ok = True
    for r in [p for p in ps if 3 < p <= 101]:
        for a in range(r):
            for b in range(r):
                if (
                    (a * a) % r == 1 % r
                    and (2 * a * b) % r == 1 % r
                    and (b * b) % r == 1 % r
                ):
                    all_linear_polys_not_square_ok = False

    # 6. Boundaries at r = 3.
    # (X - 1)^2 = X^2 - 2X + 1 = X^2 + X + 1 over F_3.
    boundary_r3_square_exists = False
    for a in range(3):
        for b in range(3):
            if (
                (a * a) % 3 == 1
                and (2 * a * b) % 3 == 1
                and (b * b) % 3 == 1
            ):
                boundary_r3_square_exists = True
    boundary_r3_scalar_matrix_exists = False
    for c in range(3):
        if charpoly_coeffs(c, 0, 0, c, 3) == (1, 1, 1):
            boundary_r3_scalar_matrix_exists = True

    # 7. For every prime r > 3, no scalar cI has charpoly X^2 + X + 1.
    all_r_gt3_no_scalar_ok = True
    for r in [p for p in ps if p > 3]:
        for c in range(r):
            if charpoly_coeffs(c, 0, 0, c, r) == (1, 1, 1):
                all_r_gt3_no_scalar_ok = False

    result = {
        "ok": True,
        "num_r1mod6_primes_checked": len(p_r1),
        "num_r5mod6_primes_checked": len(p_r5),
        "all_roots_order3_ok": all_roots_order3_ok,
        "all_r5mod6_no_root_ok": all_r5mod6_no_root_ok,
        "all_companion_non_scalar_ok": all_companion_non_scalar_ok,
        "all_bruteforce_matrices_non_scalar_ok": all_bruteforce_matrices_non_scalar_ok,
        "bruteforce_matrix_count_ok": bruteforce_matrix_count_ok,
        "total_bruteforce_matrices_checked": total_matrices_checked,
        "all_linear_polys_not_square_ok": all_linear_polys_not_square_ok,
        "boundary_r3_square_exists": boundary_r3_square_exists,
        "boundary_r3_scalar_matrix_exists": boundary_r3_scalar_matrix_exists,
        "all_r_gt3_no_scalar_ok": all_r_gt3_no_scalar_ok,
    }
    # Ensure all boolean checks are true before declaring ok.
    for k, v in result.items():
        if isinstance(v, bool) and k not in (
            "ok",
            "boundary_r3_square_exists",
            "boundary_r3_scalar_matrix_exists",
        ):
            if not v:
                result["ok"] = False
    if not boundary_r3_square_exists or not boundary_r3_scalar_matrix_exists:
        result["ok"] = False

    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
