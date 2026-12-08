"""Exhaustive small-prime point-count check; no logarithm algorithm."""
import json
from math import isqrt


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def point_count(p):
    roots = [0] * p
    for y in range(p):
        roots[y * y % p] += 1
    return 1 + sum(roots[(x * x * x - x) % p] for x in range(p))


def main():
    primes = [p for p in range(5, 1201) if prime(p)]
    orders = [3, 5, 7, 11, 13, 17, 19, 23]
    tests = []
    for r in orders:
        for p in primes:
            if (p + 1) % (4 * r) == 0:
                count = point_count(p)
                assert count == p + 1 and count % r == 0
                tests.append((r, p))
    assert set(r for r, p in tests) == set(orders)
    print(json.dumps(dict(ok=True, subgroup_orders=len(orders), pairs=len(tests),
                          distinct_fields=len(set(p for r, p in tests)),
                          largest_field=max(p for r, p in tests)), sort_keys=True))


if __name__ == "__main__":
    main()
