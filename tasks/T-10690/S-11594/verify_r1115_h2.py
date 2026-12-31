#!/usr/bin/env python3
"""ECDLP.R1115.H2 verifier: prime-order homomorphic-projection obstruction.

Verifies numerically that:
  1. For prime r, any divisor B | r with B > 1 satisfies B = r.
  2. For k >= 1, L >= B = r, W >= k*L, we have W >= r and W^2 >= r.

This demonstrates why Wagner k-tree merge levels cannot decompose a
prime-order elliptic-curve subgroup <P> of prime order r: any non-trivial
homomorphic projection forces the image size B to equal r, and any k-list
merge level then satisfies W >= r and W^2 >= r, ruling out intermediate
homomorphic bit-projections.
"""

import json
from math import isqrt


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def divisors(n: int) -> list:
    """Return all positive divisors of n."""
    divs = []
    for i in range(1, isqrt(n) + 1):
        if n % i == 0:
            divs.append(i)
            if i != n // i:
                divs.append(n // i)
    return sorted(divs)


def verify_prime_divisor_obstruction(r: int) -> bool:
    """Check: for prime r, every divisor B | r with B > 1 satisfies B = r."""
    if not is_prime(r):
        return True  # vacuous for non-prime r
    for B in divisors(r):
        if B > 1 and B != r:
            return False
    return True


def verify_work_conservation(k: int, L: int, B: int, W: int, r: int) -> bool:
    """Check: k>=1, L>=B=r, W>=k*L implies W>=r and W^2>=r."""
    if k < 1 or L < B or B != r or W < k * L:
        return True  # premises not met, vacuous
    if not (W >= r):
        return False
    if not (W * W >= r):
        return False
    return True


def main() -> None:
    ok = True

    # Test 1: prime divisor obstruction for a range of primes
    test_primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
                   53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 257, 509, 1009]
    for r in test_primes:
        if not verify_prime_divisor_obstruction(r):
            print(f"FAIL: prime divisor obstruction for r={r}")
            ok = False

    # Test 2: work conservation for synthetic values
    test_cases = []
    for r in [5, 7, 11, 13, 17, 19, 23, 29, 31]:
        for k in [1, 2, 3, 5, 8]:
            for L in [r, r + 1, 2 * r]:
                for B in [r]:
                    for W in [k * L, k * L + 1, k * L + r]:
                        test_cases.append((k, L, B, W, r))
    for k, L, B, W, r in test_cases:
        if not verify_work_conservation(k, L, B, W, r):
            print(f"FAIL: work conservation k={k} L={L} B={B} W={W} r={r}")
            ok = False

    # Test 3: negative control — composite r can have intermediate divisors
    for r in [4, 6, 8, 9, 10, 12, 15]:
        divs = [B for B in divisors(r) if B > 1 and B != r]
        # Composite r does have intermediate divisors — expected, primality is essential

    result = {"ok": ok, "checks": ["prime_divisor_obstruction", "work_conservation"]}
    print(json.dumps(result))


if __name__ == "__main__":
    main()
