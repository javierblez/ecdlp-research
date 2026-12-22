#!/usr/bin/env python3
"""Pure-stdlib verifier for the secp256k1 embedding-degree checklist profile."""
from __future__ import annotations

import json
import time

P = 2 ** 256 - 2 ** 32 - 977
N = 115792089237316195423570985008687907852837564279074904382605163141518161494337
ORDER = (N - 1) // 6
FACTORS = [2, 2, 2, 2, 2, 149, 631, 107361793816595537,
           174723607534414371449, 341948486974166000522343609283189]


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
    assert 2 ** 255 < P < 2 ** 256
    assert 2 ** 255 < N < 2 ** 256
    assert is_prime_candidate(P) and is_prime_candidate(N)
    prod = 1
    for q in FACTORS:
        assert is_prime_candidate(q)
        prod *= q
    assert prod == ORDER
    assert N - 1 == 6 * ORDER
    assert 2 ** 253 < ORDER < 2 ** 254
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
