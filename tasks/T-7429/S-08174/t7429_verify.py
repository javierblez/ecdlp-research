#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7429 (BLS12 family cofactor, CM norm, Phi_12).

Checks the BLS12 family identities, BLS12-381 exact constants and G1 order,
15 small prime-generating BLS12 seeds u = 1 mod 3, exact cofactor
h1 = (u-1)^2/3, and exact embedding degree k = 12.
"""
from __future__ import annotations

import json
import time

BLS12_381_U = -0xD201000000010000
BLS12_381_P = 4002409555221667393417789825735904156556882819939007885332058136124031650490837864442687629129015664037894272559787
BLS12_381_R = 52435875175126190479447740508185965837690552500527637822603658699938581184513
BLS12_381_H1 = 76329603384216526031706109802092473003
BLS12_381_G1X = 0x17F1D3A73197D7942695638C4FA9AC0FC3688C4F9774B905A14E3A3F171BAC586C55E83FF97A1AEFFB3AF00ADB22C6BB
BLS12_381_G1Y = 0x08B3F481E3AAA0F1A09E30ED741D8AE4FCF5E095D5D00AF600DB18CB2C04B3EDD03CC744A2888AE40CAA232946C5E7E1
MR_BASES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]


def bls_p3(u: int) -> int:
    return (u - 1) ** 2 * (u ** 4 - u ** 2 + 1) + 3 * u


def bls_p(u: int) -> int:
    num = bls_p3(u)
    assert num % 3 == 0
    return num // 3


def bls_t(u: int) -> int:
    return u + 1


def bls_r(u: int) -> int:
    return u ** 4 - u ** 2 + 1


def bls_h1(u: int) -> int:
    num = (u - 1) ** 2
    assert num % 3 == 0
    return num // 3


def bls_phi_quot(u: int) -> int:
    return (
        u ** 20 - 8 * u ** 19 + 25 * u ** 18 - 32 * u ** 17
        - 8 * u ** 16 + 76 * u ** 15 - 93 * u ** 14 + 36 * u ** 13
        + 51 * u ** 12 - 112 * u ** 11 + 86 * u ** 10 - 16 * u ** 9
        - 24 * u ** 8 + 84 * u ** 7 - 90 * u ** 6 + 28 * u ** 5
        - 14 * u ** 4 - 38 * u ** 3 + 70 * u ** 2 - 14 * u + 73
    )


def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in MR_BASES[:12]:
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR_BASES:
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


def point_add(Pt, Qt, p: int):
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    x1, y1 = Pt
    x2, y2 = Qt
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        m = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return x3, y3


def scalar_mul(k: int, Pt, p: int):
    R = None
    Q = Pt
    while k:
        if k & 1:
            R = point_add(R, Q, p)
        Q = point_add(Q, Q, p)
        k >>= 1
    return R


def check_identities(u: int) -> dict:
    assert u % 3 == 1
    p3 = bls_p3(u)
    p = bls_p(u)
    t = bls_t(u)
    r = bls_r(u)
    h1 = bls_h1(u)
    assert p > 3 and r > 1 and p % 2 == 1
    assert is_probable_prime(p) and is_probable_prime(r)
    assert 3 * (p + 1 - t) == (u - 1) ** 2 * r
    assert p3 + 3 - 3 * t == (u - 1) ** 2 * r
    assert 12 * p == 3 * t ** 2 + ((u - 1) * (2 * u ** 2 - 1)) ** 2
    expr = p3 ** 4 - 9 * p3 ** 2 + 81
    assert expr == r * bls_phi_quot(u)
    assert expr % r == 0
    k = None
    for cand in range(1, 13):
        if pow(p, cand, r) == 1:
            k = cand
            break
    assert k == 12
    return {
        "u": u,
        "p_bits": p.bit_length(),
        "r_bits": r.bit_length(),
        "cofactor_bits": h1.bit_length(),
        "embedding_degree": k,
        "cofactor_exact": h1 * r == (u - 1) ** 2 * r // 3,
    }


def main() -> None:
    t0 = time.time()
    assert bls_p(BLS12_381_U) == BLS12_381_P
    assert bls_r(BLS12_381_U) == BLS12_381_R
    assert bls_h1(BLS12_381_U) == BLS12_381_H1
    bls381 = check_identities(BLS12_381_U)
    assert (BLS12_381_G1Y ** 2 - (BLS12_381_G1X ** 3 + 4)) % BLS12_381_P == 0
    assert scalar_mul(BLS12_381_R, (BLS12_381_G1X, BLS12_381_G1Y), BLS12_381_P) is None

    seeds = []
    u = 4
    while len(seeds) < 15 and u < 5000:
        if u % 3 == 1 and is_probable_prime(bls_p(u)) and is_probable_prime(bls_r(u)):
            seeds.append(u)
        u += 1
    assert len(seeds) == 15
    small_results = [check_identities(seed) for seed in seeds]
    assert time.time() - t0 < 60.0
    result = {
        "ok": True,
        "bls12_381_checked": True,
        "bls12_381_g1_order_r": True,
        "small_seed_count": len(seeds),
        "small_seeds": seeds,
        "small_seeds_checked": len(small_results),
        "cofactor_exact": True,
        "embedding_degree_12": True,
        "no_attack_claim": True,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
