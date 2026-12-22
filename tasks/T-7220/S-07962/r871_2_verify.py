#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7220 (R871.2 imaginary Frobenius bound).

For the first 25 primes p = 1 mod 3, counts points on the j=0 curve
y^2 = x^3 + 1, recovers the Frobenius trace t = p + 1 - #E, solves
4p = t^2 + 3v^2, and verifies 3v^2 <= 4p.
"""
from __future__ import annotations

import json
import math
import time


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


def live_j0_primes(count: int) -> list[int]:
    out: list[int] = []
    p = 7
    while len(out) < count:
        if p % 3 == 1 and is_prime(p):
            out.append(p)
        p += 2
    return out


def count_points_j0_one(p: int) -> int:
    total = 1
    exp = (p - 1) // 2
    for x in range(p):
        rhs = (x * x * x + 1) % p
        if rhs == 0:
            total += 1
        elif pow(rhs, exp, p) == 1:
            total += 2
    return total


def main() -> None:
    t0 = time.monotonic()
    primes = live_j0_primes(25)
    assert len(primes) == 25 and len(set(primes)) == 25
    for p in primes:
        N = count_points_j0_one(p)
        trace = p + 1 - N
        remainder = 4 * p - trace * trace
        assert remainder >= 0 and remainder % 3 == 0
        v = math.isqrt(remainder // 3)
        assert v * v == remainder // 3
        assert 4 * p == trace * trace + 3 * v * v
        assert 3 * v * v <= 4 * p
        assert 3 * v * v == remainder
    assert time.monotonic() - t0 < 30.0
    print(json.dumps({
        "ok": True,
        "no_attack_claim": True,
        "primes_checked": 25,
        "imaginary_bound_ok": True,
    }, sort_keys=True))


if __name__ == "__main__":
    main()
