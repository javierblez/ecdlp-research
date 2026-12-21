#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-0104:R104.1 (Sextic-twist Cornacchia norm identities)."""
import json
import math


def is_prime(n):
    return n >= 2 and all(n % d != 0 for d in range(2, math.isqrt(n) + 1))


def cornacchia_4p(p):
    """Find (a, b) with 4*p = a^2 + 3*b^2."""
    for b in range(1, math.isqrt((4 * p) // 3) + 1):
        rem = 4 * p - 3 * b * b
        a = math.isqrt(rem)
        if a * a == rem:
            return a, b
    raise ValueError(f"No Cornacchia solution for p={p}")


def main():
    primes = [p for p in range(7, 500) if p % 6 == 1 and is_prime(p)][:20]
    checked = 0
    for p in primes:
        a, b = cornacchia_4p(p)
        assert 4 * p == a * a + 3 * b * b
        assert 16 * p == (a + 3 * b) ** 2 + 3 * (a - b) ** 2
        assert 16 * p == (a - 3 * b) ** 2 + 3 * (a + b) ** 2
        assert (a + 3 * b) % 2 == 0 and (a - 3 * b) % 2 == 0
        t1 = a
        t2 = (a + 3 * b) // 2
        t3 = (a - 3 * b) // 2
        assert t1 - t2 - t3 == 0
        checked += 1
    print(json.dumps({
        "step": "R104.1",
        "primes_checked": checked,
        "all_sextic_norm_identities_hold": True,
    }, indent=2))


if __name__ == "__main__":
    main()
