#!/usr/bin/env python3
"""Pure-stdlib verifier for the P-384 smooth-split/Frobenius arithmetic profile."""
from __future__ import annotations

import json
import time

P = 39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319
N = 39402006196394479212279040100143613805079739270465446667946905279627659399113263569398956308152294913554433653942643
TRACE = P + 1 - N
SMOOTH_MINUS = 2 * 19 * 67
SMOOTH_PLUS = 8294852539983051000582603300801325694509059208642560
PM_FACTOR = 807145746439
PM_LARGE = 19173790298027098165721053155794528970226934547887232785722672956982046098136719667167519737147526097
PP_FACTOR = 22253377
PP_LARGE = 213458640757090462592068633975230757544124954331352889061
SMOOTH_MINUS_FULL = SMOOTH_MINUS * PM_FACTOR
SMOOTH_PLUS_FULL = SMOOTH_PLUS * PP_FACTOR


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


def has_root(ell: int, t: int) -> bool:
    return any((lam * lam - t * lam + P) % ell == 0 for lam in range(ell))


def main() -> None:
    t0 = time.time()
    assert 2 ** 383 < P < 2 ** 384
    assert 2 ** 383 < N < 2 ** 384
    assert TRACE == P + 1 - N
    TW = 2 * P + 2 - N
    assert (P + 1 - TW) == -TRACE
    assert TRACE * TRACE < 4 * P
    assert is_prime_candidate(P) and is_prime_candidate(N)
    assert is_prime_candidate(PM_FACTOR) and is_prime_candidate(PM_LARGE)
    assert is_prime_candidate(PP_FACTOR) and is_prime_candidate(PP_LARGE)
    assert P - 1 == SMOOTH_MINUS * PM_FACTOR * PM_LARGE
    assert P + 1 == SMOOTH_PLUS * PP_FACTOR * PP_LARGE
    assert P - 1 == SMOOTH_MINUS_FULL * PM_LARGE
    assert P + 1 == SMOOTH_PLUS_FULL * PP_LARGE
    assert 2 ** 11 < SMOOTH_MINUS < 2 ** 12
    assert 2 ** 172 < SMOOTH_PLUS < 2 ** 173
    assert 2 ** 50 < SMOOTH_MINUS_FULL < 2 ** 51
    assert 2 ** 196 < SMOOTH_PLUS_FULL < 2 ** 197
    assert SMOOTH_MINUS ** 3 < P
    assert P < SMOOTH_PLUS ** 3
    for ell in [3, 5, 7, 11, 13]:
        assert not has_root(ell, TRACE)
        assert not has_root(ell, -TRACE)
    assert time.time() - t0 < 10.0
    print(json.dumps({
        "ok": True,
        "factorization_checks": 4,
        "smooth_bound_checks": 8,
        "cube_root_checks": 2,
        "frobenius_checks": 10,
        "discriminant_checks": 2,
    }, sort_keys=True))


if __name__ == "__main__":
    main()
