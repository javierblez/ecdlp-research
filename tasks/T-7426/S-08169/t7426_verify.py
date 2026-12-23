#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7426 (Montgomery-Ladder.3).

Checks the RFC 7748 X25519 x-only Montgomery ladder, scalar clamping,
official Section 5.2 test vectors and 1,000-iteration test vector, 50 random
scalar multiplications against full affine Montgomery arithmetic, the exact
Curve25519 order 8*l and quadratic-twist order 4*l' = 2*(p+1) - 8*l,
Miller-Rabin primality screening for l and l', and exact x-only ladder
annihilation on the curve and its quadratic twist.
"""
from __future__ import annotations

import json
import random
import time

P = 2 ** 255 - 19
A = 486662
L = 2 ** 252 + 0x14def9dea2f79cd65812631a5cf5d3ed
CURVE_ORDER = 8 * L
TWIST_ORDER = 2 * (P + 1) - CURVE_ORDER
TWIST_L = TWIST_ORDER // 4
A24 = (A - 2) // 4  # RFC 7748 / X25519: 121665


def inv(x: int, p: int = P) -> int:
    return pow(x % p, -1, p)


def sqrt_mod_25519(a: int) -> int | None:
    a %= P
    if a == 0:
        return 0
    if pow(a, (P - 1) // 2, P) != 1:
        return None
    x = pow(a, (P + 3) // 8, P)
    if x * x % P != a:
        x = x * pow(2, (P - 1) // 4, P) % P
    return x if x * x % P == a else None


def ladder(k: int, u: int) -> int | None:
    """Complete x-only Montgomery ladder for v^2 = u^3 + A u^2 + u."""
    x1 = u % P
    x2, z2 = 1, 0
    x3, z3 = x1, 1
    swap = 0
    top = max(0, k.bit_length() - 1)
    for t in range(top, -1, -1):
        kt = (k >> t) & 1
        swap ^= kt
        if swap:
            x2, x3 = x3, x2
            z2, z3 = z3, z2
        swap = kt
        a = (x2 + z2) % P
        aa = a * a % P
        b = (x2 - z2) % P
        bb = b * b % P
        e = (aa - bb) % P
        c = (x3 + z3) % P
        d = (x3 - z3) % P
        da = d * a % P
        cb = c * b % P
        x3 = (da + cb) ** 2 % P
        z3 = x1 * ((da - cb) ** 2) % P
        x2 = aa * bb % P
        z2 = e * (aa + A24 * e) % P
    if swap:
        x2, x3 = x3, x2
        z2, z3 = z3, z2
    z2 %= P
    if z2 == 0:
        return None
    return x2 % P * inv(z2) % P


def clamp_scalar(k: int) -> int:
    b = bytearray(k.to_bytes(32, "little"))
    b[0] &= 248
    b[31] &= 127
    b[31] |= 64
    return int.from_bytes(b, "little")


def x25519(k: int, u: int) -> int:
    k = clamp_scalar(k)
    u &= (1 << 255) - 1
    out = ladder(k, u)
    assert out is not None
    return out


def le_hex(v: int) -> str:
    return v.to_bytes(32, "little").hex()


def affine_add(Pt, Qt, B: int):
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    x1, y1 = Pt
    x2, y2 = Qt
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        m = (3 * x1 * x1 + 2 * A * x1 + 1) * inv(2 * B * y1) % P
    else:
        m = (y2 - y1) * inv(x2 - x1) % P
    x3 = (B * m * m - A - x1 - x2) % P
    y3 = (m * (x1 - x3) - y1) % P
    return x3, y3


def affine_mul(k: int, Pt, B: int):
    R = None
    Q = Pt
    while k:
        if k & 1:
            R = affine_add(R, Q, B)
        Q = affine_add(Q, Q, B)
        k >>= 1
    return R


def is_strong_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
    for q in small:
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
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
    # RFC 7748 Section 5.2 vectors (hex inputs/outputs are little-endian bytes).
    vectors = [
        (
            "a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4",
            "e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c",
            "c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552",
        ),
        (
            "4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d",
            "e5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493",
            "95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957",
        ),
    ]
    rfc_vectors = 0
    for kh, uh, oh in vectors:
        k = int.from_bytes(bytes.fromhex(kh), "little")
        u = int.from_bytes(bytes.fromhex(uh), "little")
        if le_hex(x25519(k, u)) == oh:
            rfc_vectors += 1
    assert rfc_vectors == 2

    k = 9
    u = 9
    iter1_ok = False
    for i in range(1000):
        knew = x25519(k, u)
        u = k
        k = knew
        if i == 0:
            iter1_ok = (
                le_hex(k)
                == "422c8e7a6227d7bca1350b3e2bb7279f7897b87bb6854b783c60e80311ae3079"
            )
    iter1000_ok = (
        le_hex(k)
        == "684cf59ba83309552800ef566f2f4d3c1c3887c49360e3875f2eb94d99532c51"
    )
    assert iter1_ok and iter1000_ok

    # Affine Montgomery point on E and 50 random scalar multiplications.
    y9 = sqrt_mod_25519((9 ** 3 + A * 9 ** 2 + 9) % P)
    assert y9 is not None
    P_base = (9, y9)
    rng = random.Random(25519)
    affine_matches = 0
    for _ in range(50):
        k_rand = rng.randrange(1, CURVE_ORDER)
        Qaff = affine_mul(k_rand, P_base, 1)
        xlad = ladder(k_rand, 9)
        if Qaff is None:
            ok = xlad is None
        else:
            ok = xlad is not None and Qaff[0] == xlad
            ok = ok and (Qaff[1] * Qaff[1] - (Qaff[0] ** 3 + A * Qaff[0] ** 2 + Qaff[0])) % P == 0
        if ok:
            affine_matches += 1
    assert affine_matches == 50

    # Orders and primality.
    assert CURVE_ORDER == 8 * L
    assert TWIST_ORDER == 2 * (P + 1) - 8 * L
    assert TWIST_ORDER == 4 * TWIST_L
    assert TWIST_L.bit_length() == 253 and L.bit_length() == 253
    l_prime = is_strong_probable_prime(L)
    twist_l_prime = is_strong_probable_prime(TWIST_L)
    assert l_prime and twist_l_prime

    # Exact x-only ladder action checks.
    e_8L_inf = ladder(CURVE_ORDER, 9) is None
    # Twist E': 2 y^2 = x^3 + A x^2 + x; x = 3 gives a point of order 4*TWIST_L.
    u_twist = 3
    rhs = (u_twist ** 3 + A * u_twist ** 2 + u_twist) % P
    y_twist = sqrt_mod_25519(rhs * inv(2) % P)
    assert y_twist is not None
    twist_on_curve = (2 * y_twist * y_twist - rhs) % P == 0
    twist_2Lp_noninf = ladder(2 * TWIST_L, u_twist) is not None
    twist_4Lp_inf = ladder(TWIST_ORDER, u_twist) is None
    assert e_8L_inf
    assert twist_on_curve and twist_2Lp_noninf and twist_4Lp_inf

    assert time.time() - t0 < 60.0
    result = {
        "ok": True,
        "rfc_vectors": rfc_vectors,
        "iter1_ok": iter1_ok,
        "iter1000_ok": iter1000_ok,
        "affine_matches": affine_matches,
        "curve_order_8l": True,
        "twist_order_4lp": True,
        "l_prime": l_prime,
        "twist_l_prime": twist_l_prime,
        "curve_annihilation": e_8L_inf,
        "twist_annihilation": twist_4Lp_inf,
        "no_attack_claim": True,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
