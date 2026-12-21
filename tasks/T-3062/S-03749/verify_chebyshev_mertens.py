#!/usr/bin/env python3
"""Independent numerical verifier for Chebyshev's Prime Counting Theorem & Mertens' First Theorem."""

import json
import math
import sys


def sieve(n: int) -> list[int]:
    is_p = [True] * (n + 1)
    is_p[0] = is_p[1] = False
    for i in range(2, int(n ** 0.5) + 1):
        if is_p[i]:
            for j in range(i * i, n + 1, i):
                is_p[j] = False
    return [i for i in range(2, n + 1) if is_p[i]]


def padic_val(p: int, n: int) -> int:
    c = 0
    while n > 0 and n % p == 0:
        n //= p
        c += 1
    return c


def main() -> int:
    N = 10000
    primes = sieve(N)
    is_prime = set(primes)

    # 1. Verify Legendre's formula for n = 1..60 and primes <= 60
    for n in range(1, 61):
        fac = math.factorial(n)
        for p in primes:
            if p > n:
                break
            v_exact = padic_val(p, fac)
            v_leg = 0
            pk = p
            while pk <= n:
                v_leg += n // pk
                pk *= p
            assert v_exact == v_leg, f"Legendre mismatch at n={n}, p={p}"

    # 2. Verify primorial divisibility & central binomial valuation for m = 1..50
    for m in range(1, 51):
        c_odd = math.comb(2 * m + 1, m)
        assert c_odd <= 4 ** m
        prim = 1
        for p in primes:
            if m + 1 < p <= 2 * m + 1:
                prim *= p
        assert c_odd % prim == 0
        c_cen = math.comb(2 * m, m)
        assert 2 ** m <= c_cen
        for p in primes:
            if p > 2 * m:
                break
            v = padic_val(p, c_cen)
            lp = int(math.log(2 * m, p) + 1e-12)
            assert v <= lp

    # 3. Verify theta(n), pi(n), dyadic tail, and Mertens' first theorem for all n = 1..10000
    theta = 0.0
    mertens = 0.0
    tail = 0.0
    pi_n = 0
    log2 = math.log(2.0)
    max_mertens_err = 0.0
    for n in range(1, N + 1):
        if n in is_prime:
            lp = math.log(n)
            theta += lp
            mertens += lp / n
            tail += lp / (n * (n - 1))
            pi_n += 1
        assert theta <= 2.0 * log2 * n + 1e-12
        assert tail <= 8.0 * log2 + 1e-12
        logn = math.log(n)
        assert logn - (1.0 + 8.0 * log2) - 1e-12 <= mertens <= logn + 2.0 * log2 + 1e-12
        max_mertens_err = max(max_mertens_err, abs(mertens - logn))
        if n >= 2:
            lo_pi = (log2 / 3.0) * (n / logn)
            hi_pi = (4.0 * log2 + 2.0) * (n / logn)
            assert lo_pi - 1e-12 <= pi_n <= hi_pi + 1e-12

    print(json.dumps({
        "all_checks_pass": True,
        "legendre_checked_up_to": 60,
        "primorial_central_binom_checked_up_to": 50,
        "chebyshev_mertens_checked_up_to": N,
        "pi_10000": pi_n,
        "theta_ratio_10000": round(theta / N, 6),
        "dyadic_tail_10000": round(tail, 6),
        "max_mertens_err": round(max_mertens_err, 6),
    }))
    return 0


if __name__ == "__main__":
    sys.exit(main())
