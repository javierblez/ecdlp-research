#!/usr/bin/env python3
"""Pure-stdlib arithmetic verifier for the P-256 embedding-degree checklist profile.

Checks the inline P-256 field prime p, subgroup order n, exact embedding order
embeddingOrder = ord_n(p), prime-factor list and product, prime-divisor power
checks, order/divides n-1, bit lengths, and the no-small-embedding range.
Primality of p, n, and factors is certified in the Lean file; this Python
check validates the finite modular arithmetic independently.
"""

from __future__ import annotations

import json
import time

P = 115792089210356248762697446949407573530086143415290314195533631308867097853951
N = 115792089210356248762697446949407573529996955224135760342422259061068512044369
ORDER = 38597363070118749587565815649802524509998985074711920114140753020356170681456
FACTORS = [2, 2, 2, 2, 71, 131, 373, 3407, 17449, 38189,
           1002328039319, 187019741, 622491383,
           2624747550333869278416773953]


def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for q in small:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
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
    # P-256 Solinas prime formula and order constants.
    p_formula = 2 ** 256 - 2 ** 224 + 2 ** 192 + 2 ** 96 - 1
    assert P == p_formula and P % 2 == 1
    assert 2 ** 255 < P < 2 ** 256
    assert 2 ** 255 < N < 2 ** 256
    assert P != N
    assert is_probable_prime(P) and is_probable_prime(N)
    assert len(FACTORS) == 14
    prod = 1
    for q in FACTORS:
        assert q > 1 and is_probable_prime(q)
        prod *= q
    assert prod == ORDER
    assert ORDER * 3 == N - 1
    assert 2 ** 254 < ORDER < 2 ** 255

    # p^order == 1 mod n and prime-divisor checks.
    assert pow(P, ORDER, N) == 1
    distinct = sorted(set(FACTORS))
    for q in distinct:
        assert pow(P, ORDER // q, N) != 1

    # No small embedding degree up to 2000 (incremental modular powers).
    cur = 1
    for k in range(1, 2001):
        cur = cur * P % N
        assert cur != 1

    assert time.time() - t0 < 10.0
    result = {
        "ok": True,
        "order_bits": ORDER.bit_length(),
        "distinct_factor_checks": len(distinct),
        "small_k_checks": 2000,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
