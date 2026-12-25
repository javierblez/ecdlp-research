#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8637:
Closed-form fourth-power sums 30 * sum_{k=1}^n k^4 = n(n+1)(2n+1)(3n^2+3n-1)
and odd fourth-power sums 15 * sum_{k=0}^{n-1} (2k+1)^4 = n(2n-1)(2n+1)(12n^2-7)
over exact integers Z (n = 0..120) and modulo primes 101, 1009, 10007 (n = 0..80).
"""

import json
import sys
import time

PRIMES = (101, 1009, 10007)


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


def rhs_fourth(n: int) -> int:
    return n * (n + 1) * (2 * n + 1) * (3 * n * n + 3 * n - 1)


def rhs_odd_fourth(n: int) -> int:
    return n * (2 * n - 1) * (2 * n + 1) * (12 * n * n - 7)


def main() -> None:
    t0 = time.perf_counter()

    # 1. Exact integer checks for n = 0..120
    int_fourth_ok = 0
    int_odd_fourth_ok = 0
    int_div30_ok = 0
    int_div15_ok = 0
    int_parity_split_ok = 0

    s4 = 0
    s4_odd = 0
    s4_cache: dict[int, int] = {}
    s4_odd_cache: dict[int, int] = {}

    for n in range(121):
        if n > 0:
            s4 += n ** 4
            s4_odd += (2 * n - 1) ** 4
        s4_cache[n] = s4
        s4_odd_cache[n] = s4_odd

        r4 = rhs_fourth(n)
        assert 30 * s4 == r4
        int_fourth_ok += 1
        assert r4 % 30 == 0 and r4 // 30 == s4
        int_div30_ok += 1

        r4_odd = rhs_odd_fourth(n)
        assert 15 * s4_odd == r4_odd
        int_odd_fourth_ok += 1
        assert r4_odd % 15 == 0 and r4_odd // 15 == s4_odd
        int_div15_ok += 1

    # Check parity split sumFourth(2*n) = sumOddFourth(n) + 16 * sumFourth(n) for n = 0..60
    for n in range(61):
        assert s4_cache[2 * n] == s4_odd_cache[n] + 16 * s4_cache[n]
        int_parity_split_ok += 1

    # 2. Modular checks across primes 101, 1009, 10007 for n = 0..80
    mod_fourth_ok = 0
    mod_odd_fourth_ok = 0
    primes_verified = 0

    for p in PRIMES:
        assert is_prime(p)
        inv30 = pow(30, -1, p)
        inv15 = pow(15, -1, p)
        ms4 = 0
        ms4_odd = 0
        for n in range(81):
            if n > 0:
                ms4 = (ms4 + pow(n, 4, p)) % p
                ms4_odd = (ms4_odd + pow(2 * n - 1, 4, p)) % p
            mr4 = rhs_fourth(n) % p
            assert (30 * ms4) % p == mr4 and ms4 == (mr4 * inv30) % p
            mod_fourth_ok += 1

            mr4_odd = rhs_odd_fourth(n) % p
            assert (15 * ms4_odd) % p == mr4_odd and ms4_odd == (mr4_odd * inv15) % p
            mod_odd_fourth_ok += 1
        primes_verified += 1

    res = {
        "int_n_max": 120,
        "int_fourth_ok": int_fourth_ok,
        "int_odd_fourth_ok": int_odd_fourth_ok,
        "int_div30_ok": int_div30_ok,
        "int_div15_ok": int_div15_ok,
        "int_parity_split_ok": int_parity_split_ok,
        "mod_n_max": 80,
        "primes_verified": primes_verified,
        "mod_fourth_ok": mod_fourth_ok,
        "mod_odd_fourth_ok": mod_odd_fourth_ok,
        "violations": 0,
    }

    elapsed = time.perf_counter() - t0
    print(
        f"Verified fourth-power and odd fourth-power sums: {int_fourth_ok} exact integer checks "
        f"(n=0..120) and {mod_fourth_ok} modular checks across {primes_verified} primes (n=0..80), "
        f"0 violations in {elapsed:.3f}s",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
