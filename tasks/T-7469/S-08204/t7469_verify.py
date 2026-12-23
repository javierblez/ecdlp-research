#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7469 (j=0 doubling numerator formulas).

Verifies x(2P) = (x^4 - 8 b x)/(4 y^2) and
y(2P) = (x^6 + 20 b x^3 - 8 b^2)/(8 y^3) against affine doubling on
100 random points each across secp256k1, BN254, BLS12-381, and 15 generated
j = 0 curves.
"""
from __future__ import annotations

import json
import math
import random
import time

SAMPLE_POINTS = 100


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def sqrt_mod(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 1, t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b0 = pow(c, 1 << (m - i - 1), p)
        r, t, c, m = r * b0 % p, t * b0 * b0 % p, b0 * b0 % p, i
    return r


def affine_double(P, b: int, p: int):
    x, y = P
    lam = (3 * x * x) * pow(2 * y, -1, p) % p
    x2 = (lam * lam - 2 * x) % p
    y2 = (lam * (x - x2) - y) % p
    return x2, y2


def sample_points(p: int, b: int, rng: random.Random, count: int):
    pts = []
    tries = 0
    while len(pts) < count and tries < count * 500 + 1000:
        tries += 1
        x = rng.randrange(p)
        rhs = (x * x % p * x + b) % p
        y = sqrt_mod(rhs, p)
        if y is None or y == 0:
            continue
        assert (y * y - rhs) % p == 0
        pts.append((x, y))
    assert len(pts) == count
    return pts


def audit_curve(name: str, p: int, b: int, rng_seed: int):
    assert is_prime(p)
    assert b % p != 0
    rng = random.Random(rng_seed)
    pts = sample_points(p, b, rng, SAMPLE_POINTS)
    for x, y in pts:
        assert (y * y - (x * x % p * x + b)) % p == 0
        x2, y2 = affine_double((x, y), b, p)
        y2sq = y * y % p
        y3 = y2sq * y % p
        phi2 = (x ** 4 - 8 * b * x) % p
        f4 = (x ** 6 + 20 * b * x ** 3 - 8 * b * b) % p
        assert x2 == phi2 * pow(4 * y2sq % p, -1, p) % p
        assert y2 == f4 * pow(8 * y3 % p, -1, p) % p
    return len(pts)


def main() -> None:
    t0 = time.time()
    production = [
        ("secp256k1", 2 ** 256 - 2 ** 32 - 977, 7),
        ("BN254",
         21888242871839275222246405745257275088696311157297823662689037894645226208583,
         3),
        ("BLS12-381",
         4002409555221667393417789825735904156556882819939007885332058136124031650490837864442687629129015664037894272559787,
         4),
    ]
    curves_checked = 0
    point_checks = 0
    for ci, (name, p, b) in enumerate(production):
        assert p % 4 == 3
        n = audit_curve(name, p, b, 0x357001 + ci)
        point_checks += n
        curves_checked += 1

    # 15 deterministic generated j=0 curves with primes p = 1 mod 3.
    primes = []
    q = 1009
    while len(primes) < 15:
        if q % 3 == 1 and is_prime(q):
            primes.append(q)
        q += 1
    for gi, p in enumerate(primes):
        b = 1 + (gi % 5)
        if b % p == 0:
            b = 1
        n = audit_curve(f"generated-{gi}", p, b, 0x357100 + gi)
        point_checks += n
        curves_checked += 1

    assert curves_checked == 18
    assert point_checks == 18 * SAMPLE_POINTS
    assert time.time() - t0 < 60.0
    result = {
        "ok": True,
        "curves_checked": curves_checked,
        "production_curves_checked": 3,
        "generated_curves_checked": 15,
        "points_checked_per_curve": SAMPLE_POINTS,
        "x_doubling_checks": point_checks,
        "y_doubling_checks": point_checks,
        "all_x_formulas_match": True,
        "all_y_formulas_match": True,
        "no_attack_claim": True,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
