#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Mobius Inversion, Euler Totient Divisor Sum, & Finite Domains."""
import json
import math
import time


def mobius(n):
    if n == 1:
        return 1
    d = 2
    cnt = 0
    tmp = n
    while d * d <= tmp:
        if tmp % d == 0:
            tmp //= d
            if tmp % d == 0:
                return 0
            cnt += 1
        d += 1
    if tmp > 1:
        cnt += 1
    return -1 if cnt % 2 == 1 else 1


def totient(n):
    return sum(1 for k in range(1, n + 1) if math.gcd(k, n) == 1)


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def verify_all():
    checked = 0
    for n in range(1, 61):
        divs = divisors(n)
        assert sum(totient(d) for d in divs) == n
        assert sum(mobius(d) for d in divs) == (1 if n == 1 else 0)
        assert sum(mobius(d) * (n // d) for d in divs) == totient(n)
        checked += 1
    # Finite integral domain Z/pZ for p = 29: every nonzero a has inverse
    p = 29
    for a in range(1, p):
        invs = [b for b in range(1, p) if (a * b) % p == 1]
        assert len(invs) == 1
    return checked


def main():
    t0 = time.perf_counter()
    c = verify_all()
    elapsed = round(time.perf_counter() - t0, 4)
    out = {
        "all_checks_passed": True,
        "mobius_totient_n_checked": c,
        "elapsed_s": elapsed,
        "no_sub_sqrt_claim": True,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
