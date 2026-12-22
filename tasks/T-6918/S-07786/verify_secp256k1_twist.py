#!/usr/bin/env python3
"""Pure-stdlib verifier for the secp256k1 quadratic-twist arithmetic profile."""
from __future__ import annotations

import json
import math
import time

P = 115792089237316195423570985008687907853269984665640564039457584007908834671663
N = 115792089237316195423570985008687907852837564279074904382605163141518161494337
TRACE = P + 1 - N
TWIST = 2 * P + 2 - N
LARGE = 1013176677300131846900870239606035638738100997248092069256697437031
SMALL = [3, 13, 3319, 22639]
DISC_FACTORS = [3, 79, 349, 2698097, 1359580455984873519493666411]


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
    for a in small + [41, 43, 47]:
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
    assert P == 2**256 - 2**32 - 977
    assert TRACE == 432420386565659656852420866390673177327
    assert TWIST == P + 1 + TRACE
    assert TWIST == (3**2) * (13**2) * 3319 * 22639 * LARGE
    assert 2**219 < LARGE < 2**220
    for q in SMALL + [LARGE]:
        assert is_prime_candidate(q)
    assert math.gcd(N, TWIST) == 1
    disc = TRACE * TRACE - 4 * P
    target = -(3**3) * (79**2) * (349**2) * (2698097**2) * (1359580455984873519493666411**2)
    assert disc == target
    assert time.time() - t0 < 10.0
    print(json.dumps({
        "ok": True,
        "twist_bits": TWIST.bit_length(),
        "large_bits": LARGE.bit_length(),
        "cofactor_gcd": 1,
    }, sort_keys=True))


if __name__ == "__main__":
    main()
