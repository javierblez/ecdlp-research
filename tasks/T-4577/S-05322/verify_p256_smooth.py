#!/usr/bin/env python3
"""Pure-stdlib verifier for the P-256 smooth-split/Frobenius arithmetic profile."""
from __future__ import annotations

import json
import time

P = 2 ** 256 - 2 ** 224 + 2 ** 192 + 2 ** 96 - 1
N = 115792089210356248762697446949407573529996955224135760342422259061068512044369
TRACE = P + 1 - N

PM1_SMALL = [2, 3, 5, 5, 17, 257, 641, 1531, 65537, 490463, 6700417]
PM1_LARGE = 835945042244614951780389953367877943453916927241
PP1_LARGE = 11318308927973941931404914103
PP1_MID = 67280421310721
PP1_SMALL = 274177
SMOOTH_MINUS = 2 * 3 * 5 * 5 * 17 * 257 * 641 * 1531 * 65537 * 490463 * 6700417
SMOOTH_PLUS = 2 ** 96 * 7 * PP1_SMALL * PP1_MID


def is_prime_candidate(n: int) -> bool:
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for q in small:
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in small + [41, 43, 47, 53, 59, 61]:
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def has_frob_root(ell: int) -> bool:
    return any((lam * lam - TRACE * lam + P) % ell == 0
               for lam in range(ell))


def main() -> None:
    t0 = time.time()
    assert 2 ** 255 < P < 2 ** 256
    assert 2 ** 255 < N < 2 ** 256
    assert TRACE == P + 1 - N
    assert is_prime_candidate(P) and is_prime_candidate(N)
    assert all(is_prime_candidate(q) for q in PM1_SMALL)
    assert is_prime_candidate(PM1_LARGE)
    assert is_prime_candidate(PP1_LARGE) and is_prime_candidate(PP1_MID)
    assert is_prime_candidate(PP1_SMALL)

    prod_minus = 1
    for q in PM1_SMALL:
        prod_minus *= q
    assert prod_minus == SMOOTH_MINUS
    assert P - 1 == SMOOTH_MINUS * PM1_LARGE
    assert 2 ** 96 < SMOOTH_MINUS < 2 ** 97
    assert P < SMOOTH_MINUS ** 3

    assert P + 1 == SMOOTH_PLUS * PP1_LARGE
    assert 2 ** 162 < SMOOTH_PLUS < 2 ** 163
    assert P < SMOOTH_PLUS ** 3

    flags = {3: True, 5: True, 7: False, 11: True, 13: True}
    for ell, expected in flags.items():
        assert is_prime_candidate(ell)
        assert has_frob_root(ell) == expected

    assert time.time() - t0 < 10.0
    result = {
        "ok": True,
        "factorization_checks": 2,
        "smooth_bound_checks": 4,
        "cube_root_checks": 2,
        "frobenius_checks": len(flags),
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
