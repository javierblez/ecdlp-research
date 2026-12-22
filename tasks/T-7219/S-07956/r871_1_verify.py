#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7219 (R871.1 Hasse trace bound).

Checks the CM norm equation 4*p = t^2 + 3*v^2 and the Hasse bound
t^2 <= 4*p on:
  * standard j=0 curves: secp256k1, BN254, BLS12-381;
  * 25 actually point-counted small j=0 curves y^2 = x^3 + 1 over primes
    p = 1 mod 3.

No attack or security claim is made.
"""
from __future__ import annotations

import json
import math
import time

SECP_P = 2 ** 256 - 2 ** 32 - 977
SECP_N = 115792089237316195423570985008687907852837564279074904382605163141518161494337
SECP_T = SECP_P + 1 - SECP_N
SECP_V = 303414439467246543595250775667605759171

BN254_P = 21888242871839275222246405745257275088696311157297823662689037894645226208583
BN254_R = 21888242871839275222246405745257275088548364400416034343698204186575808495617
BN254_T = BN254_P + 1 - BN254_R
BN254_V = 147946756881789319010696353538189108491

BLS_P = 4002409555221667393417789825735904156556882819939007885332058136124031650490837864442687629129015664037894272559787
BLS_R = 52435875175126190479447740508185965837690552500527637822603658699938581184513
BLS_H = 0x396c8c005555e1568c00aaab0000aaab
BLS_N = BLS_H * BLS_R
BLS_T = BLS_P + 1 - BLS_N
BLS_V = 2310096550715768212670172227226928237551693238409523516757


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


def milestone_bases() -> list[int]:
    bases: list[int] = []
    p = 7
    while len(bases) < 25:
        if p % 3 == 1 and is_prime(p):
            bases.append(p)
        p += 2
    return bases


def count_j0_curve(p: int) -> int:
    """Count points on y^2 = x^3 + 1 over F_p, including infinity."""
    total = 1
    exp = (p - 1) // 2
    for x in range(p):
        rhs = (x * x * x + 1) % p
        if rhs == 0:
            total += 1
        elif pow(rhs, exp, p) == 1:
            total += 2
    return total


def check_identity(name: str, p: int, t: int, v: int) -> dict:
    assert 4 * p == t * t + 3 * v * v, name
    assert t * t <= 4 * p, name
    return {
        "p_bits": p.bit_length(),
        "trace": t,
        "v_bits": v.bit_length(),
        "identity": True,
        "hasse_bound": True,
    }


def main() -> None:
    t0 = time.monotonic()

    standard = {
        "secp256k1": check_identity("secp256k1", SECP_P, SECP_T, SECP_V),
        "bn254": check_identity("bn254", BN254_P, BN254_T, BN254_V),
        "bls12_381": check_identity("bls12_381", BLS_P, BLS_T, BLS_V),
    }
    # BLS12-381's trace also matches the BLS parameter u + 1.
    assert BLS_T == -0xD201000000010000 + 1

    primes = milestone_bases()
    assert len(primes) == 25 and len(set(primes)) == 25
    live_rows = []
    for p in primes:
        N = count_j0_curve(p)
        trace = p + 1 - N
        rem = 4 * p - trace * trace
        assert rem >= 0 and rem % 3 == 0
        v = math.isqrt(rem // 3)
        assert v * v == rem // 3
        assert 4 * p == trace * trace + 3 * v * v
        assert trace * trace <= 4 * p
        live_rows.append({"p": p, "N": N, "t": trace, "v": v})

    assert time.monotonic() - t0 < 30.0
    print(json.dumps({
        "ok": True,
        "standard_curves": standard,
        "live_j0_primes": len(live_rows),
        "live_j0_verified": True,
        "no_attack_claim": True,
    }, sort_keys=True))


if __name__ == "__main__":
    main()
