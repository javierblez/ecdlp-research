#!/usr/bin/env python3
r"""
T-9719 (Wave R982 Step 1): Deterministic finite-field verifier for a = 0 Jacobian
projective doubling soundness (Y^2 = X^3 + b*Z^6), universal 64*Y^6 cofactor identity,
affine projection compatibility, and CM phi-equivariance on secp256k1 + 5 j=0 curves.
"""

import json
import random
import sys
import time

SEED = 9719

SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_G = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)
SECP_BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE

SMALL_CURVES = [
    (4003, 2, 4111),
    (8011, 14, 8191),
    (12043, 5, 11827),
    (16069, 2, 15823),
    (1009, 1, 1021),
]


def ec_add(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = (3 * x1 * x1) % p * pow((2 * y1) % p, -1, p) % p
    else:
        m = ((y2 - y1) % p) * pow((x2 - x1) % p, -1, p) % p
    x3 = (m * m - x1 - x2) % p
    return (x3, (m * (x1 - x3) - y1) % p)


def ec_mul(k: int, P, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def jac_dbl(X: int, Y: int, Z: int, p: int):
    x2 = (9 * pow(X, 4, p) - 8 * X * Y * Y) % p
    y2 = (3 * X * X * (4 * X * Y * Y - x2) - 8 * pow(Y, 4, p)) % p
    z2 = (2 * Y * Z) % p
    return x2, y2, z2


def on_jac0(b: int, X: int, Y: int, Z: int, p: int) -> bool:
    return (Y * Y - (pow(X, 3, p) + b * pow(Z, 6, p))) % p == 0


def find_beta(p: int) -> int:
    exp = (p - 1) // 3
    for g in range(2, p):
        c = pow(g, exp, p)
        if c != 1 and (c * c + c + 1) % p == 0:
            return c
    raise RuntimeError(p)


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0
    on_curve_checks = 0
    off_curve_cofactor_checks = 0
    phi_checks = 0

    # 1. secp256k1: certify unreduced [n]G = O, test 60 randomized Jacobian points
    if ec_mul(SECP_N, SECP_G, SECP_P) is not None:
        violations += 1
    if ec_mul(SECP_N - 1, SECP_G, SECP_P) != (SECP_G[0], SECP_P - SECP_G[1]):
        violations += 1
    for _ in range(60):
        k = rng.randrange(1, SECP_N)
        P = ec_mul(k, SECP_G, SECP_P)
        u = rng.randrange(1, SECP_P)
        X = (u * u * P[0]) % SECP_P
        Y = (u * u * u * P[1]) % SECP_P
        Z = u
        if not on_jac0(7, X, Y, Z, SECP_P):
            violations += 1
        X2, Y2, Z2 = jac_dbl(X, Y, Z, SECP_P)
        if not on_jac0(7, X2, Y2, Z2, SECP_P):
            violations += 1
        # Affine projection compatibility
        inv_z = pow(Z2, -1, SECP_P)
        aff = ((X2 * inv_z * inv_z) % SECP_P, (Y2 * inv_z * inv_z * inv_z) % SECP_P)
        if aff != ec_add(P, P, SECP_P):
            violations += 1
        # CM phi-equivariance
        Xp, Yp, Zp = jac_dbl((SECP_BETA * X) % SECP_P, Y, Z, SECP_P)
        if (Xp, Yp, Zp) != ((SECP_BETA * X2) % SECP_P, Y2, Z2):
            violations += 1
        on_curve_checks += 1
        phi_checks += 1

    # 2. Small prime-field curves: on-curve checks + arbitrary off-curve 64*Y^6 cofactor checks
    for p, b, _ in SMALL_CURVES:
        beta = find_beta(p)
        # Find 40 affine points on E_b
        found = 0
        for x in range(p):
            rhs = (x * x * x + b) % p
            if rhs != 0 and pow(rhs, (p - 1) // 2, p) == 1:
                y = pow(rhs, (p + 1) // 4, p) if p % 4 == 3 else None
                if y is None:
                    # p=1009 (1 mod 4): simple scan not needed; use Tonelli-Shanks
                    q, s = p - 1, 0
                    while q % 2 == 0:
                        q //= 2
                        s += 1
                    z = 2
                    while pow(z, (p - 1) // 2, p) != p - 1:
                        z += 1
                    m, c, t, r_sq = s, pow(z, q, p), pow(rhs, q, p), pow(rhs, (q + 1) // 2, p)
                    while t != 1:
                        i, t2 = 1, (t * t) % p
                        while t2 != 1:
                            t2 = (t2 * t2) % p
                            i += 1
                        bv = pow(c, 1 << (m - i - 1), p)
                        m, c, t, r_sq = i, (bv * bv) % p, (t * bv * bv) % p, (r_sq * bv) % p
                    y = r_sq
                u = rng.randrange(1, p)
                X, Y, Z = (u * u * x) % p, (u * u * u * y) % p, u
                X2, Y2, Z2 = jac_dbl(X, Y, Z, p)
                if not on_jac0(b, X2, Y2, Z2, p):
                    violations += 1
                inv_z = pow(Z2, -1, p)
                aff = ((X2 * inv_z * inv_z) % p, (Y2 * inv_z * inv_z * inv_z) % p)
                if aff != ec_add((x, y), (x, y), p):
                    violations += 1
                Xp, Yp, Zp = jac_dbl((beta * X) % p, Y, Z, p)
                if (Xp, Yp, Zp) != ((beta * X2) % p, Y2, Z2):
                    violations += 1
                on_curve_checks += 1
                phi_checks += 1
                found += 1
                if found >= 40:
                    break
        # 50 arbitrary off-curve triples verifying universal 64*Y^6 cofactor identity
        for _ in range(50):
            X, Y, Z = rng.randrange(p), rng.randrange(p), rng.randrange(p)
            X2, Y2, Z2 = jac_dbl(X, Y, Z, p)
            lhs = (Y2 * Y2 - (pow(X2, 3, p) + b * pow(Z2, 6, p))) % p
            rhs = (64 * pow(Y, 6, p) * (Y * Y - (pow(X, 3, p) + b * pow(Z, 6, p)))) % p
            if lhs != rhs:
                violations += 1
            off_curve_cofactor_checks += 1

    elapsed = time.perf_counter() - t0
    print(f"[timing] elapsed_s={elapsed:.4f}", file=sys.stderr)
    out = {
        "ok": (violations == 0),
        "seed": SEED,
        "curves_checked": 1 + len(SMALL_CURVES),
        "on_curve_checks": on_curve_checks,
        "off_curve_cofactor_checks": off_curve_cofactor_checks,
        "phi_equiv_checks": phi_checks,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
