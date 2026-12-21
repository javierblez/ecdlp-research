#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-0104:R104.2 (Sextic-twist group-order conservation)."""
import json
import math


def is_prime(n):
    return n >= 2 and all(n % d != 0 for d in range(2, math.isqrt(n) + 1))


def count_j0(p, b):
    cnt = 1
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            cnt += 2
    return cnt


def main():
    primes = [p for p in range(7, 300) if p % 6 == 1 and is_prime(p)][:15]
    checked = 0
    for p in primes:
        # Find primitive root g mod p so g^0..g^5 represent all 6 sextic twist classes
        g = next(x for x in range(2, p) if all(pow(x, (p - 1) // q, p) != 1 for q in range(2, p) if (p - 1) % q == 0 and is_prime(q)))
        orders = [count_j0(p, pow(g, k, p)) for k in range(6)]
        assert sum(orders) == 6 * (p + 1)
        # Quadratic twist pairs: k and k+3
        for k in range(3):
            assert orders[k] + orders[k + 3] == 2 * (p + 1)
        checked += 1
    print(json.dumps({
        "step": "R104.2",
        "primes_checked": checked,
        "all_twist_order_sums_exact": True,
    }, indent=2))


if __name__ == "__main__":
    main()
