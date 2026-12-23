#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7471 (CM omega equivariance of phi2/f4).

Verifies phi2(b, omega*x) = omega*phi2(b,x) mod p and
f4(b, omega*x) = f4(b,x) mod p on 200 deterministic random x in F_p for
secp256k1, BN254, BLS12-381, and 15 primes p = 1 mod 3.
"""
from __future__ import annotations

import json
import random
import time

SAMPLES = 200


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


def primitive_cube_root(p: int) -> int:
    g = 2
    while True:
        w = pow(g, (p - 1) // 3, p)
        if w != 1 and (w * w + w + 1) % p == 0:
            return w
        g += 1


def phi2(b: int, x: int, p: int) -> int:
    return (pow(x, 4, p) - 8 * b * x) % p


def f4(b: int, x: int, p: int) -> int:
    x3 = pow(x, 3, p)
    return (x3 * x3 + 20 * b * x3 - 8 * b * b) % p


def audit_curve(p: int, b: int, rng_seed: int):
    assert p % 3 == 1 and is_prime(p) and b % p != 0
    w = primitive_cube_root(p)
    assert pow(w, 3, p) == 1 and (w * w + w + 1) % p == 0 and w != 1
    rng = random.Random(rng_seed)
    phi2_ok = 0
    f4_ok = 0
    for _ in range(SAMPLES):
        x = rng.randrange(p)
        wx = w * x % p
        assert phi2(b, wx, p) == w * phi2(b, x, p) % p
        assert f4(b, wx, p) == f4(b, x, p)
        phi2_ok += 1
        f4_ok += 1
    return phi2_ok, f4_ok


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
    curves = 0
    phi_checks = 0
    f4_checks = 0
    for ci, (name, p, b) in enumerate(production):
        a, c = audit_curve(p, b, 0x357701 + ci)
        phi_checks += a
        f4_checks += c
        curves += 1

    primes = []
    q = 1009
    while len(primes) < 15:
        if q % 3 == 1 and is_prime(q):
            primes.append(q)
        q += 1
    for gi, p in enumerate(primes):
        b = 1 + (gi % 5)
        a, c = audit_curve(p, b, 0x357800 + gi)
        phi_checks += a
        f4_checks += c
        curves += 1

    assert curves == 18
    assert phi_checks == 18 * SAMPLES and f4_checks == 18 * SAMPLES
    assert time.time() - t0 < 60.0
    result = {
        "ok": True,
        "curves_checked": curves,
        "production_curves_checked": 3,
        "generated_primes_checked": 15,
        "random_x_per_curve": SAMPLES,
        "phi2_equivariance_checks": phi_checks,
        "f4_invariance_checks": f4_checks,
        "all_phi2_equivariant": True,
        "all_f4_invariant": True,
        "no_attack_claim": True,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
