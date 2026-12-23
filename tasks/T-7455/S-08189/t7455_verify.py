#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7455 (Simplified SWU non-square coverage).

Verifies the exact Legendre-product identity
(g(x1)/p) * (g(x2)/p) = -1 and measures the empirical branch-1 vs branch-2
selection balance across 1,000 deterministic random inputs u on the RFC 9380
isogenous curves E'_secp256k1 (Z=-11) and E'_BLS12-381 (Z=11).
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


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return 1 if r == 1 else -1


def cmov(a: int, b: int, cond: bool) -> int:
    return b if cond else a


def sqrt_ratio_3mod4(u: int, v: int, p: int, Z: int):
    assert p % 4 == 3 and v % p != 0
    c1 = (p - 3) // 4
    neg_z = (-Z) % p
    assert pow(neg_z, (p - 1) // 2, p) == 1
    c2 = pow(neg_z, (p + 1) // 4, p)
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


def swu_point(u: int, p: int, A: int, B: int, Z: int):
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
                rng_seed: int, samples: int = 1000):
    assert legendre(Z, p) == -1
    rng = random.Random(rng_seed)
    checked = 0
    branch1 = 0
    branch2 = 0
    while checked < samples:
        u = rng.randrange(1, p)
        t = Z * u * u % p
        den = (t * t + t) % p
        if den == 0:
            continue
        inv_den = pow(den, -1, p)
        inv_a = pow(A, -1, p)
        x1 = ((-B * inv_a) % p) * (1 + inv_den) % p
        x2 = t * x1 % p
        g1 = (x1 * x1 % p * x1 + A * x1 + B) % p
        g2 = (x2 * x2 % p * x2 + A * x2 + B) % p
        if u == 0 or g1 == 0 or g2 == 0:
            continue
        # Exact algebraic product identity g1*g2 = Z*(Z*u^3*g1)^2.
        assert g1 * g2 % p == Z * (Z * u * u % p * u % p * g1 % p) ** 2 % p
        leg1 = legendre(g1, p)
        leg2 = legendre(g2, p)
        assert leg1 * leg2 == -1
        assert legendre(g1 * g2 % p, p) == -1
        assert (leg1 == 1) != (leg2 == 1)
        # Constant-time SWU branch and point landing.
        x, y, is_gx1_square = swu_point(u, p, A, B, Z)
        assert is_gx1_square == (leg1 == 1)
        assert x == (x1 if is_gx1_square else x2)
        assert (y * y - (x * x % p * x + A * x + B)) % p == 0
        if is_gx1_square:
            branch1 += 1
        else:
            branch2 += 1
        checked += 1
    assert branch1 + branch2 == samples
    assert branch1 > 0 and branch2 > 0
    assert abs(branch1 - branch2) < samples // 5  # balance close to 50/50
    return {
        "name": name,
        "checked": checked,
        "legendre_product_neg_one": checked,
        "branch1_count": branch1,
        "branch2_count": branch2,
    }


def main() -> None:
    t0 = time.time()
    secp = audit_curve("secp256k1", SECP_P, SECP_A, SECP_B, SECP_Z, 0x355501)
    bls = audit_curve("bls12-381", BLS_P, BLS_A, BLS_B, BLS_Z, 0x355502)
    assert time.time() - t0 < 60.0
    result = {
        "ok": True,
        "curves_checked": 2,
        "secp256k1_checked": secp["checked"],
        "secp256k1_branch1_count": secp["branch1_count"],
        "secp256k1_branch2_count": secp["branch2_count"],
        "bls12_381_checked": bls["checked"],
        "bls12_381_branch1_count": bls["branch1_count"],
        "bls12_381_branch2_count": bls["branch2_count"],
        "legendre_product_neg_one_all": True,
        "branch_balance_near_half": True,
        "no_attack_claim": True,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
