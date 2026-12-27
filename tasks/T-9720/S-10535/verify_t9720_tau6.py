#!/usr/bin/env python3
r"""
T-9720 (Wave R982 Step 2): Deterministic finite-field verification of Jacobian CM
soundness and order-6 periodicity / distinctness of tau(X,Y,Z) = (beta*X, -Y, Z)
on secp256k1 and 5 prime-order j=0 CM curves.
"""

import json
import random
import sys
import time

SEED = 9720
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


def on_jac0(b: int, X: int, Y: int, Z: int, p: int) -> bool:
    return (Y * Y - (pow(X, 3, p) + b * pow(Z, 6, p))) % p == 0


def tau_step(beta: int, P, p: int):
    return ((beta * P[0]) % p, (-P[1]) % p, P[2])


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
    orbits_checked = 0

    if ec_mul(SECP_N, SECP_G, SECP_P) is not None:
        violations += 1

    # 1. secp256k1: 60 random Jacobian points
    for _ in range(60):
        k = rng.randrange(1, SECP_N)
        P = ec_mul(k, SECP_G, SECP_P)
        u = rng.randrange(1, SECP_P)
        J0 = ((u * u * P[0]) % SECP_P, (u * u * u * P[1]) % SECP_P, u)
        orb = [J0]
        cur = J0
        for _ in range(6):
            cur = tau_step(SECP_BETA, cur, SECP_P)
            if not on_jac0(7, cur[0], cur[1], cur[2], SECP_P):
                violations += 1
            orb.append(cur)
        if orb[6] != J0 or orb[3] != (J0[0], (-J0[1]) % SECP_P, J0[2]) or len(set(orb[:6])) != 6:
            violations += 1
        orbits_checked += 1

    # 2. Small curves: 50 Jacobian points per curve
    for p, b, _ in SMALL_CURVES:
        beta = find_beta(p)
        cnt = 0
        for x in range(1, p):
            rhs = (x * x * x + b) % p
            if rhs != 0 and pow(rhs, (p - 1) // 2, p) == 1:
                if p % 4 == 3:
                    y = pow(rhs, (p + 1) // 4, p)
                else:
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
                J0 = ((u * u * x) % p, (u * u * u * y) % p, u)
                orb = [J0]
                cur = J0
                for _ in range(6):
                    cur = tau_step(beta, cur, p)
                    if not on_jac0(b, cur[0], cur[1], cur[2], p):
                        violations += 1
                    orb.append(cur)
                if orb[6] != J0 or orb[3] != (J0[0], (-J0[1]) % p, J0[2]) or len(set(orb[:6])) != 6:
                    violations += 1
                orbits_checked += 1
                cnt += 1
                if cnt >= 50:
                    break

    elapsed = time.perf_counter() - t0
    print(f"[timing] elapsed_s={elapsed:.4f}", file=sys.stderr)
    out = {
        "ok": (violations == 0),
        "seed": SEED,
        "curves_checked": 1 + len(SMALL_CURVES),
        "orbits_checked": orbits_checked,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
