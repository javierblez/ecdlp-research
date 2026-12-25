#!/usr/bin/env python3
"""
T-9435 (`ECDLP.R970J0.H3`): Companion deterministic verifier for the order-6
Eisenstein unit rotation rot(a, b) = (b, b - a), norm invariance, period 6,
GLV kernel preservation, and secp256k1 G_6 orbit correspondence.

Pure-stdlib, deterministic (SEED=9435), flat timing-free ECDLP_RESULT_JSON.
"""

import json
import random
import sys
import time

SEED = 9435

# secp256k1 parameters & GLV endomorphism
SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
SECP_LAM = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
SECP_G = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)
# Standard secp256k1 shortest GLV kernel basis vectors (a + b*lam = 0 mod r)
SECP_V1 = (0x3086D221A7D46BCDE86C90E49284EB15, -0xE4437ED6010E88286F547FA90ABFE4C3)
SECP_V2 = (0x114CA50F7A8E2F3F657C1108D9D44CFD8, 0x3086D221A7D46BCDE86C90E49284EB15)


def eis_norm(a: int, b: int) -> int:
    return a * a - a * b + b * b


def rot(v):
    return (v[1], v[1] - v[0])


def rot_inv(v):
    return (v[0] - v[1], v[0])


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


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
        lam = ((3 * x1 * x1) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, P, p: int):
    if k == 0 or P is None:
        return None
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(P, p), p)
    R = None
    Q = P
    n = k
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        n >>= 1
    return R


def phi_neg(P, beta: int, p: int):
    """Order-6 automorphism [-phi](x, y) = (beta*x, -y) corresponding to rot (-omega)."""
    return None if P is None else ((beta * P[0]) % p, (-P[1]) % p)


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    # 1. Verify all algebraic properties on 500 random nonzero ℤ^2 vectors
    lattice_checks = 0
    for _ in range(500):
        a = rng.randrange(-10**9, 10**9)
        b = rng.randrange(-10**9, 10**9)
        if a == 0 and b == 0:
            a = 1
        n0 = eis_norm(a, b)
        cur = (a, b)
        orbit = [cur]
        for step in range(1, 7):
            cur = rot(cur)
            if eis_norm(cur[0], cur[1]) != n0:
                violations += 1
            if step < 6:
                if cur == (a, b):
                    violations += 1
                orbit.append(cur)
            else:
                if cur != (a, b):
                    violations += 1
        if len(set(orbit)) != 6:
            violations += 1
        if orbit[3] != (-a, -b):
            violations += 1
        if rot_inv(rot((a, b))) != (a, b) or rot(rot_inv((a, b))) != (a, b) or rot_inv((a, b)) != orbit[5]:
            violations += 1
        if sum(v[0] for v in orbit) != 0 or sum(v[1] for v in orbit) != 0:
            violations += 1
        # Check determinant preservation with a second random vector
        a2 = rng.randrange(-10**9, 10**9)
        b2 = rng.randrange(-10**9, 10**9)
        r1 = rot((a, b))
        r2 = rot((a2, b2))
        if (r1[0] * r2[1] - r1[1] * r2[0]) != (a * b2 - b * a2):
            violations += 1
        lattice_checks += 1

    # 2. Verify secp256k1 GLV kernel lattice invariance & curve G_6 orbit correspondence
    secp_lam_ok = ((SECP_LAM * SECP_LAM + SECP_LAM + 1) % SECP_R == 0)
    secp_beta_ok = ((SECP_BETA * SECP_BETA + SECP_BETA + 1) % SECP_P == 0)
    secp_rG_zero = (ec_mul_unreduced(SECP_R, SECP_G, SECP_P) is None)
    secp_rm1G_neg = (ec_mul_unreduced(SECP_R - 1, SECP_G, SECP_P) == ec_neg(SECP_G, SECP_P))
    secp_phi_ok = (ec_mul_unreduced(SECP_LAM, SECP_G, SECP_P) == ((SECP_BETA * SECP_G[0]) % SECP_P, SECP_G[1]))
    if not (secp_lam_ok and secp_beta_ok and secp_rG_zero and secp_rm1G_neg and secp_phi_ok):
        violations += 1

    # Check shortest basis vectors V1, V2 and 30 random integer combinations stay in GLV kernel under rot^k
    glv_kernel_checks = 0
    for c1, c2 in [(1, 0), (0, 1)] + [(rng.randrange(-100, 101), rng.randrange(-100, 101)) for _ in range(28)]:
        v = (c1 * SECP_V1[0] + c2 * SECP_V2[0], c1 * SECP_V1[1] + c2 * SECP_V2[1])
        if (v[0] + v[1] * SECP_LAM) % SECP_R != 0:
            violations += 1
        n0 = eis_norm(v[0], v[1])
        if n0 % SECP_R != 0:
            violations += 1
        cur = v
        for _ in range(6):
            cur = rot(cur)
            if (cur[0] + cur[1] * SECP_LAM) % SECP_R != 0 or eis_norm(cur[0], cur[1]) != n0:
                violations += 1
        if cur != v:
            violations += 1
        glv_kernel_checks += 1

    # Verify rot^k on scalar decomposition matches [-phi]^k on 10 secp256k1 points
    secp_orbit_checks = 0
    for _ in range(10):
        a0 = rng.randrange(1, 10**6)
        b0 = rng.randrange(1, 10**6)
        P_cur = ec_mul_unreduced((a0 + b0 * SECP_LAM) % SECP_R, SECP_G, SECP_P)
        v_cur = (a0, b0)
        seen_pts = set()
        for _ in range(6):
            seen_pts.add(P_cur)
            v_cur = rot(v_cur)
            P_cur = phi_neg(P_cur, SECP_BETA, SECP_P)
            P_expected = ec_mul_unreduced((v_cur[0] + v_cur[1] * SECP_LAM) % SECP_R, SECP_G, SECP_P)
            if P_cur != P_expected:
                violations += 1
        if len(seen_pts) != 6 or v_cur != (a0, b0):
            violations += 1
        secp_orbit_checks += 1

    print("=== T-9435 (`ECDLP.R970J0.H3`): Order-6 Eisenstein Rotation Verifier ===")
    print(f"Random nonzero Z^2 vectors verified (norm, period 6, exact order 6, inv, det, zero-sum): {lattice_checks}/500")
    print(f"secp256k1 certified (unreduced [r]G=O, phi=[lam]G): {secp_rG_zero and secp_phi_ok}")
    print(f"secp256k1 GLV kernel rot-invariance checks: {glv_kernel_checks}/30, G_6 point-orbit checks: {secp_orbit_checks}/10")
    print(f"violations = {violations}")

    elapsed = time.perf_counter() - t0
    print(f"[stderr] elapsed_s={elapsed:.3f}", file=sys.stderr)

    result = {
        "task": "T-9435",
        "seed": SEED,
        "lattice_checks": lattice_checks,
        "secp256k1_certified": bool(secp_lam_ok and secp_beta_ok and secp_rG_zero and secp_rm1G_neg and secp_phi_ok),
        "glv_kernel_checks": glv_kernel_checks,
        "secp_orbit_checks": secp_orbit_checks,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
