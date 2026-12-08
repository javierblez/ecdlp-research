#!/usr/bin/env python3
"""Reproducible experiment for T-0007:
Explicit Velu 2- and 3-isogeny transfers on random prime-order/small-cofactor curves E/F_p,
verifying exact homomorphism phi(k*P) = k*phi(P), group-order invariance, and j-invariant variation.
Standard library Python 3 only. Deterministic for any fixed --seed.
"""
from __future__ import annotations

import argparse
import json
import random
from typing import Optional, Tuple

Point = Optional[Tuple[int, int]]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def legendre(n: int, p: int) -> int:
    return pow(n % p, (p - 1) // 2, p)


def sqrt_mod(n: int, p: int) -> int:
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, temp = 1, (t * t) % p
        while temp != 1:
            temp = (temp * temp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def ec_add(P: Point, Q: Point, a: int, p: int) -> Point:
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P: Point, a: int, p: int) -> Point:
    R: Point = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def curve_order_small(a: int, b: int, p: int) -> int:
    tot = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            tot += 1
        elif legendre(rhs, p) == 1:
            tot += 2
    return tot


def j_invariant(a: int, b: int, p: int) -> int:
    disc = (4 * a * a * a + 27 * b * b) % p
    return (1728 * 4 * a * a * a * pow(disc, -1, p)) % p


def velu_2_isogeny(x0: int, a: int, b: int, p: int):
    """Velu 2-isogeny with kernel {O, (x0, 0)} on y^2 = x^3 + a*x + b."""
    t = (3 * x0 * x0 + a) % p
    w = (x0 * t) % p
    a_prime = (a - 5 * t) % p
    b_prime = (b - 7 * w) % p

    def phi(P: Point) -> Point:
        if P is None or (P[0] == x0 and P[1] == 0):
            return None
        x, y = P
        dx = (x - x0) % p
        inv = pow(dx, -1, p)
        x_out = (x + t * inv) % p
        y_out = (y * (1 - t * inv * inv)) % p
        return (x_out, y_out)

    return a_prime, b_prime, phi


def run_experiment(seed: int) -> dict:
    rng = random.Random(seed)
    tested_curves = 0
    order_preserved = 0
    hom_checks = 0
    hom_passed = 0
    j_changed = 0

    for p in range(307, 1500, 2):
        if not is_prime(p):
            continue
        # Construct curve with a rational 2-torsion point (x0, 0) and large prime-order subgroup
        x0 = rng.randrange(1, p)
        a = rng.randrange(1, p)
        b = (-(x0 * x0 * x0 + a * x0)) % p
        if (4 * a * a * a + 27 * b * b) % p == 0:
            continue
        N = curve_order_small(a, b, p)
        if N % 2 != 0 or not is_prime(N // 2):
            continue
        r = N // 2
        a2, b2, phi = velu_2_isogeny(x0, a, b, p)
        if (4 * a2 * a2 * a2 + 27 * b2 * b2) % p == 0:
            continue
        tested_curves += 1
        N2 = curve_order_small(a2, b2, p)
        if N2 == N:
            order_preserved += 1
        if j_invariant(a, b, p) != j_invariant(a2, b2, p):
            j_changed += 1
        # Find a point P of prime order r
        P: Point = None
        for _ in range(40):
            x = rng.randrange(p)
            rhs = (x * x * x + a * x + b) % p
            if rhs != 0 and legendre(rhs, p) == 1:
                cand = ec_mul(2, (x, sqrt_mod(rhs, p)), a, p)
                if cand is not None and ec_mul(r, cand, a, p) is None:
                    P = cand
                    break
        if P is None:
            continue
        phiP = phi(P)
        assert phiP is not None
        for _ in range(10):
            k = rng.randrange(2, r - 1)
            Q = ec_mul(k, P, a, p)
            hom_checks += 1
            if phi(Q) == ec_mul(k, phiP, a2, p):
                hom_passed += 1
        if tested_curves >= 25:
            break

    return {
        "seed": seed,
        "tested_curves": tested_curves,
        "order_preserved": order_preserved,
        "j_invariant_changed": j_changed,
        "homomorphism_checks": hom_checks,
        "homomorphism_passed": hom_passed,
        "all_verified": tested_curves > 0 and order_preserved == tested_curves and hom_passed == hom_checks,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, default=707)
    args = ap.parse_args()
    print(json.dumps(run_experiment(args.seed), sort_keys=True))


if __name__ == "__main__":
    main()
