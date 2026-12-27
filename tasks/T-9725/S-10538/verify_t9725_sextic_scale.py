#!/usr/bin/env python3
r"""
T-9725 (Wave R983 Step 1): Deterministic finite-field verifier for sextic scaling
isomorphism soundness OnE0 b x y <-> OnE0 (u^6 b) (u^2 x) (u^3 y) and exact
two-sided inverse psi_{u^-1} on secp256k1 + 5 prime-order j=0 CM curves.
"""

import json
import random
import sys
import time

SEED = 9725
SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_G = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)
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


def on_e0(b: int, x: int, y: int, p: int) -> bool:
    return (y * y - (pow(x, 3, p) + b)) % p == 0


def scale_pt(u: int, x: int, y: int, p: int):
    return (pow(u, 2, p) * x % p, pow(u, 3, p) * y % p)


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0
    on_curve_checks = 0
    off_curve_iff_checks = 0
    hom_checks = 0

    if ec_mul(SECP_N, SECP_G, SECP_P) is not None:
        violations += 1

    # 1. secp256k1: 60 random (u, k) pairs testing soundness, roundtrips, and group homomorphism
    for _ in range(60):
        u = rng.randrange(1, SECP_P)
        u_inv = pow(u, -1, SECP_P)
        b_scaled = (pow(u, 6, SECP_P) * 7) % SECP_P
        k = rng.randrange(1, SECP_N)
        P = ec_mul(k, SECP_G, SECP_P)
        sx, sy = scale_pt(u, P[0], P[1], SECP_P)
        if not on_e0(b_scaled, sx, sy, SECP_P):
            violations += 1
        if scale_pt(u_inv, sx, sy, SECP_P) != P:
            violations += 1
        if scale_pt(u, *scale_pt(u_inv, P[0], P[1], SECP_P), SECP_P) != P:
            violations += 1
        # Check group-law preservation psi_u(2P) == 2*psi_u(P)
        P2 = ec_add(P, P, SECP_P)
        if ec_add((sx, sy), (sx, sy), SECP_P) != scale_pt(u, P2[0], P2[1], SECP_P):
            violations += 1
        on_curve_checks += 1
        hom_checks += 1

    # 2. Small curves: on-curve + arbitrary off-curve iff checks
    for p, b, _ in SMALL_CURVES:
        for _ in range(100):
            u = rng.randrange(1, p)
            u_inv = pow(u, -1, p)
            b_scaled = (pow(u, 6, p) * b) % p
            x = rng.randrange(p)
            y = rng.randrange(p)
            sx, sy = scale_pt(u, x, y, p)
            if on_e0(b, x, y, p) != on_e0(b_scaled, sx, sy, p):
                violations += 1
            if scale_pt(u_inv, sx, sy, p) != (x, y):
                violations += 1
            if scale_pt(u, *scale_pt(u_inv, x, y, p), p) != (x, y):
                violations += 1
            off_curve_iff_checks += 1

    elapsed = time.perf_counter() - t0
    print(f"[timing] elapsed_s={elapsed:.4f}", file=sys.stderr)
    out = {
        "ok": (violations == 0),
        "seed": SEED,
        "curves_checked": 1 + len(SMALL_CURVES),
        "on_curve_checks": on_curve_checks,
        "off_curve_iff_checks": off_curve_iff_checks,
        "hom_checks": hom_checks,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
