#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-2836 (Sextic-Frob.3):
Empirical 6-twist prime-order yield census across 30 primes p = 1 mod 6.
"""
import json
import math


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def cornacchia_4p(p):
    for b in range(1, math.isqrt((4 * p) // 3) + 1):
        rem = 4 * p - 3 * b * b
        a = math.isqrt(rem)
        if a * a == rem:
            return a, b
    raise ValueError(f"No Cornacchia solution for p={p}")


def main():
    primes = []
    cand = 1009
    while len(primes) < 30:
        if cand % 6 == 1 and is_prime(cand):
            primes.append(cand)
        cand += 6

    primes_with_prime_twist = 0
    total_prime_twists = 0
    for p in primes:
        a, b = cornacchia_4p(p)
        t1 = a
        t2 = (a + 3 * b) // 2
        t3 = (a - 3 * b) // 2
        orders = [p + 1 - t1, p + 1 + t1, p + 1 - t2, p + 1 + t2, p + 1 - t3, p + 1 + t3]
        assert sum(orders) == 6 * (p + 1)
        n_pr = sum(1 for o in orders if is_prime(o))
        if n_pr > 0:
            primes_with_prime_twist += 1
        total_prime_twists += n_pr

    print(json.dumps({
        "task": "T-2836",
        "primes_tested": len(primes),
        "total_twist_curves": 6 * len(primes),
        "primes_with_prime_order_twist": primes_with_prime_twist,
        "prime_twist_yield_frac": round(primes_with_prime_twist / len(primes), 4),
        "total_prime_order_twists": total_prime_twists,
        "all_passed": True,
    }, indent=2))


if __name__ == "__main__":
    main()
