#!/usr/bin/env python3
"""
T-9449 (`ECDLP.R1072.H3`): Companion deterministic verifier for affine-projection
consistency of Jacobian doubling across secp256k1, NIST P-256, and 5 prime-field
short-Weierstrass curves (including 2-torsion, weighted-scaling & negation
equivariance, iterated [2^k]P chains, and a=-3 / a=0 M-specializations).

Pure-stdlib, deterministic (SEED=9449), flat timing-free ECDLP_RESULT_JSON.
"""

import json
import random
import sys
import time

SEED = 9449

SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_A = 0
SECP_B = 7
SECP_R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_G = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)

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


def jac_dbl(J, a: int, p: int):
    X, Y, Z = J
    Y2 = (Y * Y) % p
    S = (4 * X * Y2) % p
    Z2 = (Z * Z) % p
    Z4 = (Z2 * Z2) % p
    M = (3 * X * X + a * Z4) % p
    X3 = (M * M - 2 * S) % p
    Y3 = (M * (S - X3) - 8 * Y2 * Y2) % p
    Z3 = (2 * Y * Z) % p
    return (X3, Y3, Z3), M


def aff_dbl(P, a: int, p: int):
    if P is None or P[1] % p == 0:
        return None
    x, y = P
    slope = ((3 * x * x + a) * pow((2 * y) % p, -1, p)) % p
    x3 = (slope * slope - 2 * x) % p
    y3 = (slope * (x - x3) - y) % p
    return (x3, y3)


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


def check_point_doubling(P, a: int, b: int, p: int, rng: random.Random):
    violations = 0
    x, y = P
    Z = rng.randrange(1, p)
    J = ((x * Z * Z) % p, (y * pow(Z, 3, p)) % p, Z)
    J3, M = jac_dbl(J, a, p)
    if not jac_on_curve(J3, a, b, p):
        violations += 1
    if y == 0:
        # 2-torsion check: J3 == (M^2, -M^3, 0)
        if J3 != ((M * M) % p, (-pow(M, 3, p)) % p, 0):
            violations += 1
    else:
        A3 = aff_dbl(P, a, p)
        if jac_to_aff(J3, p) != A3:
            violations += 1
        # Check slope * Z3 == M
        slope = ((3 * x * x + a) * pow((2 * y) % p, -1, p)) % p
        if (slope * J3[2]) % p != M:
            violations += 1
        # Check weighted-scaling equivariance (lam -> lam^4)
        lam = rng.randrange(1, p)
        J_sc = jac_scale(J, lam, p)
        J3_sc, _ = jac_dbl(J_sc, a, p)
        if J3_sc != jac_scale(J3, pow(lam, 4, p), p):
            violations += 1
        # Check negation equivariance: jac_dbl(X, -Y, Z) == (X3, Y3, -Z3)
        J3_neg, _ = jac_dbl((J[0], (-J[1]) % p, J[2]), a, p)
        if J3_neg != (J3[0], J3[1], (-J3[2]) % p) or jac_to_aff(J3_neg, p) != ec_neg(A3, p):
            violations += 1
        # Check a == -3 mod p and a == 0 M-specializations
        if a == (p - 3) % p:
            Z2 = (Z * Z) % p
            if M != (3 * (J[0] - Z2) * (J[0] + Z2)) % p:
                violations += 1
        if a == 0:
            if M != (3 * J[0] * J[0]) % p:
                violations += 1
    return violations


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    # 1. Certify secp256k1 & NIST P-256 unreduced + iterated 2^k doubling chains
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

    chain_steps_verified = 0
    for G, a, b, p in [(SECP_G, SECP_A, SECP_B, SECP_P), (P256_G, P256_A, P256_B, P256_P)]:
        Jcur = (G[0], G[1], 1)
        Acur = G
        for _ in range(32):
            Jcur, _ = jac_dbl(Jcur, a, p)
            Acur = aff_dbl(Acur, a, p)
            if jac_on_curve(Jcur, a, b, p) and jac_to_aff(Jcur, p) == Acur:
                chain_steps_verified += 1
            else:
                violations += 1

    secp_checks = 0
    for _ in range(40):
        P = ec_mul_unreduced(rng.randrange(1, SECP_R), SECP_G, SECP_A, SECP_P)
        violations += check_point_doubling(P, SECP_A, SECP_B, SECP_P, rng)
        secp_checks += 1

    p256_checks = 0
    for _ in range(40):
        P = ec_mul_unreduced(rng.randrange(1, P256_R), P256_G, P256_A, P256_P)
        violations += check_point_doubling(P, P256_A, P256_B, P256_P, rng)
        p256_checks += 1

    # 2. Five small prime-field curves (including curves with rational 2-torsion y=0!)
    small_specs = [
        (101, 2, 0),            # has 2-torsion (0, 0)
        (257, 0, 7),            # a = 0
        (509, (-3) % 509, 5),   # a = -3, nonsingular
        (1009, (-1) % 1009, 0), # has three 2-torsion points (0,0), (1,0), (-1,0)
        (2003, 5, 9),
    ]
    small_point_checks = 0
    two_torsion_checks = 0
    for cp, ca, cb in small_specs:
        assert (4 * pow(ca, 3, cp) + 27 * cb * cb) % cp != 0
        for x in range(cp):
            y = mod_sqrt((x * x * x + ca * x + cb) % cp, cp)
            if y is None:
                continue
            pts = [(x, 0)] if y == 0 else [(x, y), (x, (-y) % cp)]
            for P in pts:
                violations += check_point_doubling(P, ca, cb, cp, rng)
                small_point_checks += 1
                if P[1] == 0:
                    two_torsion_checks += 1

    print("=== T-9449 (`ECDLP.R1072.H3`): Jacobian Doubling Affine Consistency Verifier ===")
    print(f"secp256k1 certified: {secp_ok} ({secp_checks} checks), NIST P-256 certified: {p256_ok} ({p256_checks} checks)")
    print(f"Iterated [2^k]G Jacobian-vs-affine chain steps verified: {chain_steps_verified}/64")
    print(f"Small curves (5 curves): {small_point_checks} full point checks (incl. {two_torsion_checks} 2-torsion points)")
    print(f"violations = {violations}")

    elapsed = time.perf_counter() - t0
    print(f"[stderr] elapsed_s={elapsed:.3f}", file=sys.stderr)

    result = {
        "task": "T-9449",
        "seed": SEED,
        "secp256k1_certified": secp_ok,
        "p256_certified": p256_ok,
        "secp256k1_checks": secp_checks,
        "p256_checks": p256_checks,
        "chain_steps_verified": chain_steps_verified,
        "small_curves_tested": len(small_specs),
        "small_point_checks": small_point_checks,
        "two_torsion_checks": two_torsion_checks,
        "total_point_checks": secp_checks + p256_checks + small_point_checks,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
