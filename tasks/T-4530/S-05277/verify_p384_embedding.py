#!/usr/bin/env python3
"""Pure-stdlib arithmetic verifier for the P-384 embedding checklist profile."""
from __future__ import annotations

import json
import time

P = 39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319
N = 39402006196394479212279040100143613805079739270465446667946905279627659399113263569398956308152294913554433653942643
Q1 = 1124679999981664229965379347
Q2 = 3055465788140352002733946906144561090641249606160407884365391979704929268480326390471
ORDER = (N - 1) // 14
FACTORS = [3, 3, 7, 13, Q1, Q2]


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


def main() -> None:
    t0 = time.time()
    assert 2 ** 383 < P < 2 ** 384
    assert 2 ** 383 < N < 2 ** 384
    assert P != N
    assert is_prime_candidate(P) and is_prime_candidate(N)
    assert is_prime_candidate(Q1) and is_prime_candidate(Q2)
    prod = 1
    for q in FACTORS:
        assert is_prime_candidate(q)
        prod *= q
    assert prod == ORDER
    assert ORDER == 3 ** 2 * 7 * 13 * Q1 * Q2
    assert ORDER * 14 == N - 1
    assert 2 ** 380 < ORDER < 2 ** 381
    assert pow(P, ORDER, N) == 1
    distinct = sorted(set(FACTORS))
    for q in distinct:
        assert pow(P, ORDER // q, N) != 1
    cur = 1
    for _ in range(2000):
        cur = cur * P % N
        assert cur != 1
    assert time.time() - t0 < 10.0
    print(json.dumps({
        "ok": True,
        "order_bits": ORDER.bit_length(),
        "distinct_factor_checks": len(distinct),
        "small_k_checks": 2000,
    }, sort_keys=True))


if __name__ == "__main__":
    main()
