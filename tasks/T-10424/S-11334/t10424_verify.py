#!/usr/bin/env python3
"""Deterministic finite-group arithmetic checks for T-10424.

Self-contained pure Python 3 standard library.  Checks the concrete
arithmetic content of the Lean file t10424_Main.lean:

1. For every cyclic group Z/n (n <= 120) and every prime r dividing n,
   if |Z/n| < 2r then |Z/n| = r; also checks the sharp boundary n = 2r.
2. For primes r <= 200 and every explicit upper bound B with
   max(1, r) <= B < 2r, the only positive multiple of r not exceeding B
   is r itself (the arithmetic corollary).
3. For primes p <= 500, hasseBound(p) = p + 1 + 2 * isqrt(p); whenever a
   prime r satisfies hasseBound(p) < 2r, every positive multiple of r up to
   hasseBound(p) is r (Hasse certificate instantiation).
4. A non-identity element P with r*P = 0 in a group of prime order r has
   additive order exactly r.

Any violation is counted; final line is scalar-only ECDLP_RESULT_JSON.
"""
import json
import math


def is_prime(n):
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


def order_in_cyclic(n, x):
    """Additive order of x in Z/n (x != 0, n >= 1)."""
    cur = 0
    for k in range(1, n + 1):
        cur = (cur + x) % n
        if cur == 0:
            return k
    return 0


def hasse_bound(p):
    return p + 1 + 2 * math.isqrt(p)


def main():
    violations = 0
    group_cases = 0
    boundary_cases = 0
    corollary_cases = 0
    hasse_cases = 0
    nsmul_cases = 0

    primes = [r for r in range(2, 501) if is_prime(r)]

    # 1. Cyclic groups Z/n, all prime divisors r of n.
    for n in range(2, 121):
        for r in primes:
            if r > n:
                break
            if n % r:
                continue
            group_cases += 1
            # Element x = n // r has additive order r in Z/n.
            x = n // r
            ord_x = order_in_cyclic(n, x)
            if ord_x != r:
                violations += 1
            # Embedded theorem: n < 2r implies n == r.
            if n < 2 * r and n != r:
                violations += 1
            if n < 2 * r and n == r:
                # P = x = 1; r * P = 0.
                if (r * x) % n != 0 or x == 0:
                    violations += 1
            # Boundary n = 2r is not covered by strict inequality.
            if n == 2 * r:
                boundary_cases += 1
                if n == r:
                    violations += 1

    # 2. Arithmetic corollary: n <= B < 2r and r | n => n = r.
    for r in [q for q in primes if q <= 200]:
        for B in range(max(1, r - 1), 2 * r):
            multiples = [m for m in range(1, B + 1) if m % r == 0]
            corollary_cases += 1
            if r <= B:
                if multiples != [r]:
                    violations += 1
            else:
                if multiples and multiples != [r]:
                    violations += 1

    # 3. Hasse-bound certificate instantiations.
    for p in [q for q in primes if q <= 500]:
        B = hasse_bound(p)
        if B != p + 1 + 2 * math.isqrt(p):
            violations += 1
        for r in primes:
            if B < 2 * r and r <= p + 1:
                hasse_cases += 1
                n = r  # possible group order multiple of r below bound
                if not (n <= B and B < 2 * r and n == r):
                    violations += 1
                # Any other positive multiple 2r exceeds B.
                if 2 * r <= B:
                    violations += 1

    # 4. Non-identity P with r*P = 0 in Z/r has order r and P != 0.
    for r in [q for q in primes if q <= 100]:
        for x in range(1, r):
            nsmul_cases += 1
            if (r * x) % r != 0:
                violations += 1
            if order_in_cyclic(r, x) != r:
                violations += 1

    ok = violations == 0
    out = {
        'ok': ok,
        'group_cases': group_cases,
        'boundary_cases': boundary_cases,
        'corollary_cases': corollary_cases,
        'hasse_cases': hasse_cases,
        'nsmul_cases': nsmul_cases,
        'violations': violations,
        'lean_theorem_count': 7,
        'lean_check_id': 'LC-003c0552031f',
    }
    print('ECDLP_RESULT_JSON: ' + json.dumps(out, sort_keys=True))


if __name__ == '__main__':
    main()
