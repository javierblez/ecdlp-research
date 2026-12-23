#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7454 (Simplified SWU cubic scaling).

Verifies g(x2) = t^3 g(x1) mod p and constant-time simplified-SWU point
landing on the RFC 9380 isogenous curves E'_secp256k1 (Z=-11) and
E'_BLS12-381 (Z=11) across 200 deterministic random inputs u per curve.
"""
from __future__ import annotations

import json
import random
import time

SECP_P = 2 ** 256 - 2 ** 32 - 977
SECP_A = 0x3f8731abdd661adca08a5558f0f5d272e953d363cb6f0e5d405447c01a444533
SECP_B = 1771
SECP_Z = (-11) % SECP_P

BLS_P = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
BLS_A = 0x144698a3b8e9433d693a02c96d4982b0ea985383ee66a8d8e8981aefd881ac98936f8da0e0f97f5cf428082d584c1d
BLS_B = 0x12e2908d11688030018b12e8753eee3b2016c1f0f24f4070a0b9c14fcef35ef55a23215a316ceaa5d1cc48e98e172be0
BLS_Z = 11


def cmov(a: int, b: int, cond: bool) -> int:
    return b if cond else a


def sqrt_ratio_3mod4(u: int, v: int, p: int, Z: int):
    """RFC 9380 Appendix F.2.1.2 sqrt_ratio for p = 3 mod 4."""
    assert p % 4 == 3 and v % p != 0
    c1 = (p - 3) // 4
    neg_z = (-Z) % p
    assert pow(neg_z, (p - 1) // 2, p) == 1
    c2 = pow(neg_z, (p + 1) // 4, p)
    assert c2 * c2 % p == neg_z
    tv1 = v * v % p
    tv2 = u * v % p
    tv1 = tv1 * tv2 % p
    y1 = pow(tv1, c1, p)
    y1 = y1 * tv2 % p
    y2 = y1 * c2 % p
    tv3 = y1 * y1 % p
    tv3 = tv3 * v % p
    is_qr = tv3 == u % p
    y = cmov(y2, y1, is_qr)
    return is_qr, y


def map_to_curve_simple_swu(u: int, p: int, A: int, B: int, Z: int):
    """RFC 9380 Appendix F.2 straight-line Simplified SWU using CMOV."""
    u %= p
    tv1 = u * u % p
    tv1 = Z * tv1 % p
    tv2 = tv1 * tv1 % p
    tv2 = (tv2 + tv1) % p
    tv3 = (tv2 + 1) % p
    tv3 = B * tv3 % p
    tv4 = cmov(Z, (-tv2) % p, tv2 != 0)
    tv4 = A * tv4 % p
    tv2 = tv3 * tv3 % p
    tv6 = tv4 * tv4 % p
    tv5 = A * tv6 % p
    tv2 = (tv2 + tv5) % p
    tv2 = tv2 * tv3 % p
    tv6 = tv6 * tv4 % p
    tv5 = B * tv6 % p
    tv2 = (tv2 + tv5) % p
    x = tv1 * tv3 % p
    is_gx1_square, y1 = sqrt_ratio_3mod4(tv2, tv6, p, Z)
    y = tv1 * u % p
    y = y * y1 % p
    x = cmov(x, tv3, is_gx1_square)
    y = cmov(y, y1, is_gx1_square)
    e1 = (u & 1) == (y & 1)
    y = cmov((-y) % p, y, e1)
    x = x * pow(tv4, -1, p) % p
    return x, y, is_gx1_square


def audit_curve(name: str, p: int, A: int, B: int, Z: int,
                rng_seed: int, samples: int = 200):
    assert A % p != 0 and B % p != 0
    rng = random.Random(rng_seed)
    identity_ok = 0
    points_landed = 0
    branch_x1 = 0
    branch_x2 = 0
    for _ in range(samples):
        while True:
            u = rng.randrange(1, p)
            t = Z * u * u % p
            den = (t * t + t) % p
            if den != 0:
                break
        inv_den = pow(den, -1, p)
        inv_a = pow(A, -1, p)
        x1 = ((-B * inv_a) % p) * (1 + inv_den) % p
        x2 = t * x1 % p
        g1 = (x1 * x1 % p * x1 + A * x1 + B) % p
        g2 = (x2 * x2 % p * x2 + A * x2 + B) % p
        assert g2 == (t * t % p * t % p) * g1 % p
        identity_ok += 1

        x, y, is_gx1_square = map_to_curve_simple_swu(u, p, A, B, Z)
        assert (y * y - (x * x % p * x + A * x + B)) % p == 0
        direct_sq = pow(g1, (p - 1) // 2, p) == 1
        assert is_gx1_square == direct_sq
        assert x == (x1 if direct_sq else x2)
        assert (y & 1) == (u & 1)
        points_landed += 1
        if direct_sq:
            branch_x1 += 1
        else:
            branch_x2 += 1
    assert identity_ok == samples and points_landed == samples
    return {
        "name": name,
        "samples": samples,
        "identity_checks": identity_ok,
        "points_landed": points_landed,
        "branch_x1_count": branch_x1,
        "branch_x2_count": branch_x2,
    }


def main() -> None:
    t0 = time.time()
    secp = audit_curve("secp256k1", SECP_P, SECP_A, SECP_B, SECP_Z, 0x355401)
    bls = audit_curve("bls12-381", BLS_P, BLS_A, BLS_B, BLS_Z, 0x355402)
    assert time.time() - t0 < 60.0
    result = {
        "ok": True,
        "curves_checked": 2,
        "secp256k1_samples": secp["samples"],
        "secp256k1_identity_checks": secp["identity_checks"],
        "secp256k1_points_landed": secp["points_landed"],
        "bls12_381_samples": bls["samples"],
        "bls12_381_identity_checks": bls["identity_checks"],
        "bls12_381_points_landed": bls["points_landed"],
        "all_identities_exact": True,
        "all_points_on_E_prime": True,
        "no_attack_claim": True,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
