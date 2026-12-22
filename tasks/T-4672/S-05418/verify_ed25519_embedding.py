#!/usr/bin/env python3
"""Pure-stdlib verifier for the Ed25519 prime-subgroup embedding profile."""
from __future__ import annotations

import json
import time

P = 2 ** 255 - 19
L = 2 ** 252 + 27742317777372353535851937790883648493
Q1 = 198211423230930754013084525763697
Q2 = 276602624281642239937218680557139826668747
ORDER = (L - 1) // 6
FACTORS = [2, 11, Q1, Q2]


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
    assert 2 ** 254 < P < 2 ** 255
    assert 2 ** 252 < L < 2 ** 253
    assert is_prime_candidate(P) and is_prime_candidate(L)
    assert is_prime_candidate(Q1) and is_prime_candidate(Q2)
    prod = 1
    for q in FACTORS:
        assert is_prime_candidate(q)
        prod *= q
    assert prod == ORDER
    assert L - 1 == 2 ** 2 * 3 * 11 * Q1 * Q2
    assert ORDER == 2 * 11 * Q1 * Q2
    assert 2 ** 249 < ORDER < 2 ** 250
    assert pow(P, ORDER, L) == 1
    distinct = sorted(set(FACTORS))
    for q in distinct:
        assert pow(P, ORDER // q, L) != 1
    cur = 1
    for _ in range(2000):
        cur = cur * P % L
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
