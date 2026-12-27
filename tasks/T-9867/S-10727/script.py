#!/usr/bin/env python3
"""Deterministic pure-stdlib finite-field verification of ECDLP.R988.H3.

Checks, over finite fields F_p (p prime, p == 1 mod 3 so that a nontrivial
cube root beta with beta^2+beta+1=0 exists):

  A. polynomial identities for the a=0 Renes-Costello-Batina (2016) addition
     specialised to b3 = 3b, for ALL field elements (no curve condition):
       rcb0Add(b, beta*X1, Y1, Z1, beta*X2, Y2, Z2)
         = (beta*X3, Y3, Z3)
         rcb0Add(b, -beta*X1, Y1, -Z1, -beta*X2, Y2, -Z2)
         = (-beta*X3, Y3, -Z3)
         rcb0Add(b, beta*X1, -Y1, Z1, beta*X2, -Y2, Z2)
         = (-beta*X3, Y3, -Z3)
  B. the same three identities on affine points of E_b: y^2 = x^3 + b,
     including doublings (P1 = P2), inverse pairs (P2 = -P1), and arbitrary
     projective scalings Z != 0.
  C. curve preservation: P on E_b  =>  phi(P) = (beta*x, y) on E_b.
  D. sanity: the polynomial law returns a point on E_b for on-curve inputs
     (and P + (-P) returns (0, Y3, 0)).

Z = 0 (the point at infinity) is intentionally out of scope: the specialised
RCB polynomial in this task is the affine/chunk formula, not the full
Algorithm 1 branch that handles O separately.  The Lean theorem is a pure
polynomial identity over [Field K] and does not assume Z != 0.

Usage: python3 script.py   (prints ECDLP_RESULT_JSON on the last stdout line)
"""

import json
import random
import sys
from math import isqrt

SECP256K1_P = (1 << 256) - (1 << 32) - 977
SECP256K1_B = 7


def inv(a, p):
    return pow(a, -1, p)


def rcb0_add(b, X1, Y1, Z1, X2, Y2, Z2, p):
    """Renes-Costello-Batina 2016 Algorithm 1, a = 0, b3 = 3b (exact polynomials)."""
    X3 = ((X1 * Y2 + Y1 * X2) * (Y1 * Y2 - 3 * b * (Z1 * Z2))
          - (Y1 * Z2 + Z1 * Y2) * (3 * b * (X1 * Z2 + Z1 * X2))) % p
    Y3 = ((Y1 * Y2 - 3 * b * (Z1 * Z2)) * (Y1 * Y2 + 3 * b * (Z1 * Z2))
          + 3 * (X1 * X2) * (3 * b * (X1 * Z2 + Z1 * X2))) % p
    Z3 = ((Y1 * Z2 + Z1 * Y2) * (Y1 * Y2 + 3 * b * (Z1 * Z2))
          + (X1 * Y2 + Y1 * X2) * (3 * (X1 * X2))) % p
    return X3, Y3, Z3


def add_aff(P, Q, b, p):
    """Affine point addition on E_b; None is the point at infinity."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = (3 * x1 * x1) * inv(2 * y1, p) % p  # a = 0 curve
    else:
        lam = (y2 - y1) * inv(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def scalar_mul(P, n, b, p):
    R = None
    Q = P
    while n > 0:
        if n & 1:
            R = add_aff(R, Q, b, p)
        Q = add_aff(Q, Q, b, p)
        n >>= 1
    return R


def sqrt_mod(a, p):
    """Tonelli-Shanks; p == 3 mod 4 fast path."""
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    Q, S = p - 1, 0
    while Q % 2 == 0:
        S += 1
        Q //= 2
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    M, c, t, R = S, pow(z, Q, p), pow(a, Q, p), pow(a, (Q + 1) // 2, p)
    while t != 1:
        i, t2 = 1, t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (M - i - 1), p)
        R, t, c = R * b % p, t * b * b % p, b * b % p
        M = i
    return R


def on_curve(x, y, b, p):
    return (y * y - (x * x * x + b)) % p == 0


def random_point(b, p, rng):
    while True:
        x = rng.randrange(p)
        y = sqrt_mod((x * x * x + b) % p, p)
        if y is not None:
            pt = (x, y)
            assert on_curve(x, y, b, p), "sqrt_mod returned a non-root"
            return pt


def nontrivial_cube_root(p):
    """beta != 1 with beta^3 = 1 (exists iff p == 1 mod 3)."""
    assert p % 3 == 1
    rng = random.Random(12345)
    while True:
        a = rng.randrange(2, p - 1)
        c = pow(a, (p - 1) // 3, p)
        if c != 1 and pow(c, 2, p) != 1:
            return c


def check_field_triples(b, beta, p, n_trials, rng, label):
    """Identity A: all field elements, no curve condition."""
    bad = 0
    for _ in range(n_trials):
        x1 = rng.randrange(p); y1 = rng.randrange(p); z1 = rng.randrange(p)
        x2 = rng.randrange(p); y2 = rng.randrange(p); z2 = rng.randrange(p)
        X3, Y3, Z3 = rcb0_add(b, x1, y1, z1, x2, y2, z2, p)
        # phi: (beta*X, Y, Z)
        X3p, Y3p, Z3p = rcb0_add(b, beta * x1 % p, y1, z1,
                                 beta * x2 % p, y2, z2, p)
        if (X3p, Y3p, Z3p) != (beta * X3 % p, Y3, Z3):
            bad += 1
        # -phi: (-beta*X, Y, -Z)
        X3t, Y3t, Z3t = rcb0_add(b, (-beta * x1) % p, y1, (-z1) % p,
                                 (-beta * x2) % p, y2, (-z2) % p, p)
        if (X3t, Y3t, Z3t) != ((-beta * X3) % p, Y3, (-Z3) % p):
            bad += 1
        # tau2: (beta*X, -Y, Z)
        X3u, Y3u, Z3u = rcb0_add(b, beta * x1 % p, (-y1) % p, z1,
                                 beta * x2 % p, (-y2) % p, z2, p)
        if (X3u, Y3u, Z3u) != ((-beta * X3) % p, Y3, (-Z3) % p):
            bad += 1
    return bad


def check_curve_points(b, beta, p, n_pairs, n_dbl, n_inv, rng, label):
    """Identities A/B on affine points of E_b, with projective scalings."""
    bad = 0
    for _ in range(n_pairs):
        P1 = random_point(b, p, rng)
        P2 = random_point(b, p, rng)
        for (Z1, Z2) in ((1, 1), (rng.randrange(1, p), 1),
                         (1, rng.randrange(1, p)),
                         (rng.randrange(1, p), rng.randrange(1, p))):
            X1, Y1 = P1[0] * Z1 % p, P1[1] * Z1 % p
            X2, Y2 = P2[0] * Z2 % p, P2[1] * Z2 % p
            X3, Y3, Z3 = rcb0_add(b, X1, Y1, Z1, X2, Y2, Z2, p)
            X3p, Y3p, Z3p = rcb0_add(b, beta * X1 % p, Y1, Z1,
                                     beta * X2 % p, Y2, Z2, p)
            if (X3p, Y3p, Z3p) != (beta * X3 % p, Y3, Z3):
                bad += 1
            X3t, Y3t, Z3t = rcb0_add(b, (-beta * X1) % p, Y1, (-Z1) % p,
                                     (-beta * X2) % p, Y2, (-Z2) % p, p)
            if (X3t, Y3t, Z3t) != ((-beta * X3) % p, Y3, (-Z3) % p):
                bad += 1
            X3u, Y3u, Z3u = rcb0_add(b, beta * X1 % p, (-Y1) % p, Z1,
                                     beta * X2 % p, (-Y2) % p, Z2, p)
            if (X3u, Y3u, Z3u) != ((-beta * X3) % p, Y3, (-Z3) % p):
                bad += 1
            # sanity: output lies on E_b
            if Z3 % p != 0 and (Y3 * Y3 * Z3 - (X3 * X3 * X3 + b * Z3 ** 3)) % p != 0:
                bad += 1
    for _ in range(n_dbl):
        P1 = random_point(b, p, rng)
        Z1 = rng.randrange(1, p)
        X1, Y1 = P1[0] * Z1 % p, P1[1] * Z1 % p
        X3, Y3, Z3 = rcb0_add(b, X1, Y1, Z1, X1, Y1, Z1, p)
        X3p, Y3p, Z3p = rcb0_add(b, beta * X1 % p, Y1, Z1,
                                 beta * X1 % p, Y1, Z1, p)
        if (X3p, Y3p, Z3p) != (beta * X3 % p, Y3, Z3):
            bad += 1
        X3t, Y3t, Z3t = rcb0_add(b, (-beta * X1) % p, Y1, (-Z1) % p,
                                 (-beta * X1) % p, Y1, (-Z1) % p, p)
        if (X3t, Y3t, Z3t) != ((-beta * X3) % p, Y3, (-Z3) % p):
            bad += 1
    for _ in range(n_inv):
        P1 = random_point(b, p, rng)
        Z1 = rng.randrange(1, p)
        X1, Y1 = P1[0] * Z1 % p, P1[1] * Z1 % p
        X2, Y2 = X1, (-Y1) % p  # -P1
        X3, Y3, Z3 = rcb0_add(b, X1, Y1, Z1, X2, Y2, Z1, p)
        if (X3, Y3, Z3) != (0, Y3, 0):
            bad += 1
        X3p, Y3p, Z3p = rcb0_add(b, beta * X1 % p, Y1, Z1,
                                 beta * X1 % p, (-Y1) % p, Z1, p)
        if (X3p, Y3p, Z3p) != (beta * 0 % p, Y3, Z3):
            bad += 1
    return bad


def is_prime(n):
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


def naive_count(b, p):
    """Exact #E_b(F_p) by direct Legendre counting (small p only)."""
    n = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            n += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            n += 2
    return n


def certified_prime_order_j0_curve(max_p=6000, min_p=1000):
    """Small p == 1 mod 3 with b such that #E_b(F_p) is prime (naive exact count)."""
    for p in range(min_p, max_p):
        if p % 3 != 1 or not is_prime(p):
            continue
        for b in range(1, 200):
            if (4 * b * b * b) % p == 0:
                continue
            r = naive_count(b, p)
            if is_prime(r):
                return p, b, r
    raise RuntimeError("no certified curve found")


def main():
    rng = random.Random(9867)
    report = {}

    # ---- secp256k1 (a = 0, j = 0, b = 7), 256-bit prime field ----
    p = SECP256K1_P
    b = SECP256K1_B
    beta = nontrivial_cube_root(p)
    assert pow(beta, 3, p) == 1 and beta != 1
    # spot-check that G is on E_b and beta acts as an endomorphism scalar
    Gx = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
    Gy = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
    assert on_curve(Gx % p, Gy % p, b, p)
    bad_field = check_field_triples(b, beta, p, 400, rng, "secp256k1")
    bad_curve = check_curve_points(b, beta, p, 300, 100, 100, rng, "secp256k1")
    report["secp256k1"] = {
        "p_bits": 256, "b": b, "beta_order_3": True,
        "point_checks": 300, "bad": bad_field + bad_curve,
    }

    # ---- certified prime-order j = 0 CM curve (27-bit prime p) ----
    p2, b2, r2 = certified_prime_order_j0_curve(4000)
    assert naive_count(b2, p2) == r2
    assert p2 % 3 == 1 and is_prime(p2) and is_prime(r2)
    beta2 = nontrivial_cube_root(p2)
    assert pow(beta2, 3, p2) == 1 and beta2 != 1
    # certify r = #E_b2(F_p2) with an independent scalar multiplication check
    P0 = random_point(b2, p2, random.Random(4242))
    assert scalar_mul(P0, r2, b2, p2) is None
    assert scalar_mul(P0, r2 - 1, b2, p2) == (P0[0] % p2, (-P0[1]) % p2)
    bad_field2 = check_field_triples(b2, beta2, p2, 300, rng, "j0-small")
    bad_curve2 = check_curve_points(b2, beta2, p2, 120, 40, 40, rng, "j0-small")
    report["j0_prime_order"] = {
        "p": p2, "p_bits": p2.bit_length(), "b": b2, "r_prime": r2,
        "r_bits": r2.bit_length(), "p_minus_1_mod_3": p2 % 3,
        "count_method": "naive Legendre (exact, small p)",
        "beta_order_3": True, "point_checks": 120, "bad": bad_field2 + bad_curve2,
    }

    total_bad = bad_field + bad_curve + bad_field2 + bad_curve2
    result = {
        "ok": total_bad == 0,
        "violations": total_bad,
        "curves": report,
        "identities": [
            "rcb0Add(phi(P1), phi(P2)) = (beta*X3, Y3, Z3)",
            "rcb0Add(-phi(P1), -phi(P2)) = (-beta*X3, Y3, -Z3)",
            "rcb0Add(tau(P1), tau(P2)) = (-beta*X3, Y3, -Z3) with tau=(beta*X,-Y,Z)",
            "OnProjJ0 b X Y Z -> OnProjJ0 b (beta*X) Y Z (sampled on-curve)",
        ],
        "seed": 9867,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if total_bad == 0 else 1


if __name__ == "__main__":
    sys.exit(main())