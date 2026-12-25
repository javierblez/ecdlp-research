#!/usr/bin/env python3
"""
T-9447 (`ECDLP.R1072.H1`): Companion deterministic verifier for Jacobian-to-affine
correspondence, weighted scaling invariance, equivalence-class iff, negation
equivariance, and Z = 0 infinity locus across secp256k1, NIST P-256, and 5 small
prime-field short-Weierstrass curves.

Pure-stdlib, deterministic (SEED=9447), flat timing-free ECDLP_RESULT_JSON.
"""

import json
import random
import sys
import time

SEED = 9447

# secp256k1 parameters
SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_A = 0
SECP_B = 7
SECP_R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_G = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)

# NIST P-256 parameters
P256_P = 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
P256_A = (P256_P - 3) % P256_P
P256_B = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
P256_R = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
P256_G = (
    0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296,
    0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5,
)


def aff_on_curve(P, a: int, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def jac_on_curve(J, a: int, b: int, p: int) -> bool:
    X, Y, Z = J
    Z2 = (Z * Z) % p
    Z4 = (Z2 * Z2) % p
    Z6 = (Z4 * Z2) % p
    return (Y * Y - (X * X * X + a * X * Z4 + b * Z6)) % p == 0


def jac_to_aff(J, p: int):
    X, Y, Z = J
    if Z % p == 0:
        return None
    invZ = pow(Z, -1, p)
    invZ2 = (invZ * invZ) % p
    invZ3 = (invZ2 * invZ) % p
    return ((X * invZ2) % p, (Y * invZ3) % p)


def jac_scale(J, lam: int, p: int):
    X, Y, Z = J
    l2 = (lam * lam) % p
    l3 = (l2 * lam) % p
    return ((l2 * X) % p, (l3 * Y) % p, (lam * Z) % p)


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_add(P, Q, a: int, p: int):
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


def ec_mul_unreduced(k: int, P, a: int, p: int):
    """Strictly unreduced double-and-add scalar multiplication (never k %= r)."""
    if k == 0 or P is None:
        return None
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(P, p), a, p)
    R = None
    Q = P
    n = k
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        n >>= 1
    return R


def mod_sqrt(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def test_curve_points(a: int, b: int, p: int, pts, rng: random.Random):
    checks = 0
    violations = 0
    for P in pts:
        if not aff_on_curve(P, a, b, p):
            violations += 1
            continue
        x, y = P
        Z = rng.randrange(1, p)
        J = ((x * Z * Z) % p, (y * pow(Z, 3, p)) % p, Z)
        if not jac_on_curve(J, a, b, p):
            violations += 1
        if jac_to_aff(J, p) != P:
            violations += 1
        lam = rng.randrange(1, p)
        J2 = jac_scale(J, lam, p)
        if not jac_on_curve(J2, a, b, p):
            violations += 1
        if jac_to_aff(J2, p) != P:
            violations += 1
        # Check equivalence-class scalar recovery lam_rec = Z2 / Z1
        lam_rec = (J2[2] * pow(J[2], -1, p)) % p
        if jac_scale(J, lam_rec, p) != J2:
            violations += 1
        # Check zero scaling (lam = 0) still satisfies curve equation (0, 0, 0)
        if not jac_on_curve(jac_scale(J, 0, p), a, b, p):
            violations += 1
        # Check Jacobian negation
        Jneg = (J[0], (-J[1]) % p, J[2])
        if not jac_on_curve(Jneg, a, b, p) or jac_to_aff(Jneg, p) != ec_neg(P, p):
            violations += 1
        # Check Z = 0 infinity locus (t^2, t^3, 0)
        t_inf = rng.randrange(1, p)
        Jinf = ((t_inf * t_inf) % p, pow(t_inf, 3, p), 0)
        if not jac_on_curve(Jinf, a, b, p):
            violations += 1
        t_rec = (Jinf[1] * pow(Jinf[0], -1, p)) % p
        if t_rec != t_inf:
            violations += 1
        checks += 1
    return checks, violations


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    # 1. Certify secp256k1 & NIST P-256 generators unreduced
    secp_ok = (
        aff_on_curve(SECP_G, SECP_A, SECP_B, SECP_P)
        and ec_mul_unreduced(SECP_R, SECP_G, SECP_A, SECP_P) is None
        and ec_mul_unreduced(SECP_R - 1, SECP_G, SECP_A, SECP_P) == ec_neg(SECP_G, SECP_P)
    )
    p256_ok = (
        aff_on_curve(P256_G, P256_A, P256_B, P256_P)
        and ec_mul_unreduced(P256_R, P256_G, P256_A, P256_P) is None
        and ec_mul_unreduced(P256_R - 1, P256_G, P256_A, P256_P) == ec_neg(P256_G, P256_P)
    )
    if not (secp_ok and p256_ok):
        violations += 1

    secp_pts = [ec_mul_unreduced(rng.randrange(1, SECP_R), SECP_G, SECP_A, SECP_P) for _ in range(40)]
    p256_pts = [ec_mul_unreduced(rng.randrange(1, P256_R), P256_G, P256_A, P256_P) for _ in range(40)]

    c1, v1 = test_curve_points(SECP_A, SECP_B, SECP_P, secp_pts, rng)
    c2, v2 = test_curve_points(P256_A, P256_B, P256_P, p256_pts, rng)
    violations += v1 + v2

    # 2. Five small prime-field short-Weierstrass curves (covering a=0, a=-3, general a,b)
    small_specs = [
        (101, 2, 3),
        (257, 0, 7),
        (509, (-3) % 509, 11),
        (1009, 1, 14),
        (2003, 5, 9),
    ]
    small_point_checks = 0
    for cp, ca, cb in small_specs:
        assert (4 * pow(ca, 3, cp) + 27 * cb * cb) % cp != 0
        pts = []
        for x in range(cp):
            y = mod_sqrt((x * x * x + ca * x + cb) % cp, cp)
            if y is not None:
                pts.append((x, y))
                if y != 0:
                    pts.append((x, (-y) % cp))
        cs, vs = test_curve_points(ca, cb, cp, pts, rng)
        small_point_checks += cs
        violations += vs

    print("=== T-9447 (`ECDLP.R1072.H1`): Jacobian-to-Affine & Weighted Scaling Verifier ===")
    print(f"secp256k1 certified (unreduced [r]G=O): {secp_ok}, points checked: {c1}")
    print(f"NIST P-256 certified (unreduced [r]G=O): {p256_ok}, points checked: {c2}")
    print(f"Small curves (5 curves) full point checks: {small_point_checks}")
    print(f"violations = {violations}")

    elapsed = time.perf_counter() - t0
    print(f"[stderr] elapsed_s={elapsed:.3f}", file=sys.stderr)

    result = {
        "task": "T-9447",
        "seed": SEED,
        "secp256k1_certified": secp_ok,
        "p256_certified": p256_ok,
        "secp256k1_checks": c1,
        "p256_checks": c2,
        "small_curves_tested": len(small_specs),
        "small_point_checks": small_point_checks,
        "total_point_checks": c1 + c2 + small_point_checks,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
