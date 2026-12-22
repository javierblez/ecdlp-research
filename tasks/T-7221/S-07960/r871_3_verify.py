#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7221 (R871.3 Frobenius discriminant identity).

Checks 4*p = t^2 + 3*v^2 and t^2 - 4*p = -3*v^2 for secp256k1, BN254, and
BLS12-381, deriving each trace from the standard curve/group-order data.
"""
from __future__ import annotations

import json
import time

SECP_P = 2 ** 256 - 2 ** 32 - 977
SECP_N = 115792089237316195423570985008687907852837564279074904382605163141518161494337
SECP_V = 303414439467246543595250775667605759171

BN254_P = 21888242871839275222246405745257275088696311157297823662689037894645226208583
BN254_R = 21888242871839275222246405745257275088548364400416034343698204186575808495617
BN254_V = 147946756881789319010696353538189108491

BLS_P = 4002409555221667393417789825735904156556882819939007885332058136124031650490837864442687629129015664037894272559787
BLS_R = 52435875175126190479447740508185965837690552500527637822603658699938581184513
BLS_H = 0x396c8c005555e1568c00aaab0000aaab
BLS_V = 2310096550715768212670172227226928237551693238409523516757


def verify_curve(name: str, p: int, full_order: int, v: int) -> bool:
    t = p + 1 - full_order
    assert 4 * p == t * t + 3 * v * v, name
    disc = t * t - 4 * p
    assert disc == -3 * v * v, name
    assert disc <= 0, name
    return True


def main() -> None:
    t0 = time.monotonic()
    ok_secp = verify_curve("secp256k1", SECP_P, SECP_N, SECP_V)
    ok_bn = verify_curve("bn254", BN254_P, BN254_R, BN254_V)
    ok_bls = verify_curve("bls12_381", BLS_P, BLS_H * BLS_R, BLS_V)
    t_bls = BLS_P + 1 - BLS_H * BLS_R
    assert t_bls == -0xD201000000010000 + 1
    assert ok_secp and ok_bn and ok_bls
    assert time.monotonic() - t0 < 30.0
    print(json.dumps({
        "ok": True,
        "no_attack_claim": True,
        "curves_checked": 3,
        "frobenius_discriminant_ok": True,
    }, sort_keys=True))


if __name__ == "__main__":
    main()
