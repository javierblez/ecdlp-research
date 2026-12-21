#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Fermat Two-Square, Lagrange Four-Square, & Legendre Obstruction."""
import json
import math
import time


def is_prime(n):
    if n < 2:
        return False
    for d in range(2, math.isqrt(n) + 1):
        if n % d == 0:
            return False
    return True


def verify_all():
    # 1. Fermat Two-Square iff p = 1 mod 4 for all odd primes < 200
    fermat_checked = 0
    for p in range(3, 200):
        if not is_prime(p):
            continue
        found = False
        for a in range(math.isqrt(p) + 1):
            rem = p - a * a
            b = math.isqrt(rem)
            if b * b == rem:
                found = True
                break
        assert found == (p % 4 == 1), f"p={p}"
        fermat_checked += 1

    # 2. Lagrange Four-Square for 0..100 + Legendre 8k+7 three-square obstruction
    sq = [i * i for i in range(15)]
    sq_set = set(sq)
    three_sq = {a + b + c for a in sq for b in sq for c in sq}
    four_sq = {s + d for s in three_sq for d in sq}
    for n in range(101):
        assert n in four_sq
        if n % 8 == 7:
            assert n not in three_sq
    # 3. Brahmagupta-Fibonacci (D=3) & Euler Four-Square identity
    for D in (1, 3, 7):
        a, b, c, d = 5, 2, 7, 3
        assert (a * a + D * b * b) * (c * c + D * d * d) == (a * c - D * b * d) ** 2 + D * (a * d + b * c) ** 2
    a1, a2, a3, a4 = 1, 2, 3, 5
    b1, b2, b3, b4 = 7, 11, 13, 17
    lhs = (a1**2 + a2**2 + a3**2 + a4**2) * (b1**2 + b2**2 + b3**2 + b4**2)
    rhs = (
        (a1 * b1 - a2 * b2 - a3 * b3 - a4 * b4) ** 2
        + (a1 * b2 + a2 * b1 + a3 * b4 - a4 * b3) ** 2
        + (a1 * b3 - a2 * b4 + a3 * b1 + a4 * b2) ** 2
        + (a1 * b4 + a2 * b3 - a3 * b2 + a4 * b1) ** 2
    )
    assert lhs == rhs
    return fermat_checked


def main():
    t0 = time.perf_counter()
    fc = verify_all()
    elapsed = round(time.perf_counter() - t0, 4)
    out = {
        "all_checks_passed": True,
        "fermat_odd_primes_checked": fc,
        "lagrange_range_checked": 101,
        "elapsed_s": elapsed,
        "no_sub_sqrt_claim": True,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
