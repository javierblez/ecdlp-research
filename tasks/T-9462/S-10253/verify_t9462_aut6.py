#!/usr/bin/env python3
"""
T-9462 (`ECDLP.R971J0.H3`): Companion deterministic verifier for order-6
self-automorphism recovery on E_b : y^2 = x^3 + b via u = -omega across
secp256k1 and 5 prime-field j = 0 curves (p = 1 mod 3).

Pure-stdlib, deterministic (SEED=9462), flat timing-free ECDLP_RESULT_JSON.
"""

import json
import random
import sys
import time

SEED = 9462

SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_B = 7
SECP_R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
SECP_LAM = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
SECP_G = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)


def on_eb(P, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + b)) % p == 0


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


def aut6(P, w: int, p: int):
    u = (-w) % p
    u2 = (u * u) % p
    u3 = (u2 * u) % p
    return ((u2 * P[0]) % p, (u3 * P[1]) % p)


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


def find_cube_root_of_unity(p: int) -> int:
    for g in range(2, p):
        w = pow(g, (p - 1) // 3, p)
        if w != 1 and (w * w + w + 1) % p == 0:
            return w
    raise RuntimeError("no cube root")


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    # 1. secp256k1 unreduced certification + u = -beta order-6 automorphism orbit checks
    u_secp = (-SECP_BETA) % SECP_P
    secp_ok = (
        on_eb(SECP_G, SECP_B, SECP_P)
        and ec_mul_unreduced(SECP_R, SECP_G, SECP_P) is None
        and ec_mul_unreduced(SECP_R - 1, SECP_G, SECP_P) == ec_neg(SECP_G, SECP_P)
        and (SECP_BETA * SECP_BETA + SECP_BETA + 1) % SECP_P == 0
        and pow(u_secp, 6, SECP_P) == 1
        and pow(u_secp, 3, SECP_P) == SECP_P - 1
    )
    if not secp_ok:
        violations += 1

    secp_orbit_checks = 0
    for _ in range(40):
        P = ec_mul_unreduced(rng.randrange(1, SECP_R), SECP_G, SECP_P)
        orbit = [P]
        cur = P
        for _k in range(1, 7):
            cur = aut6(cur, SECP_BETA, SECP_P)
            if not on_eb(cur, SECP_B, SECP_P):
                violations += 1
            if _k < 6:
                orbit.append(cur)
        if cur != P or len(set(orbit)) != 6:
            violations += 1
        # Verify aut6^[2] == phi == [lam] and aut6^[3] == [-1]
        if orbit[2] != ((SECP_BETA * P[0]) % SECP_P, P[1]):
            violations += 1
        if orbit[2] != ec_mul_unreduced(SECP_LAM, P, SECP_P):
            violations += 1
        if orbit[3] != ec_neg(P, SECP_P):
            violations += 1
        # Zero-sum property
        if sum(pt[0] for pt in orbit) % SECP_P != 0 or sum(pt[1] for pt in orbit) % SECP_P != 0:
            violations += 1
        secp_orbit_checks += 1

    # 2. Five small primes p = 1 (mod 3): exhaustive order-6 automorphism checks
    small_primes = [103, 199, 307, 601, 1009]
    small_point_checks = 0
    small_generic_orbits6 = 0
    for cp in small_primes:
        w = find_cube_root_of_unity(cp)
        u = (-w) % cp
        if pow(u, 6, cp) != 1 or pow(u, 3, cp) != cp - 1:
            violations += 1
        b = 7 % cp
        for x in range(cp):
            y = mod_sqrt((x * x * x + b) % cp, cp)
            if y is None:
                continue
            pts = [(x, 0)] if y == 0 else [(x, y), (x, (-y) % cp)]
            for P in pts:
                cur = P
                orb = [P]
                for k in range(1, 7):
                    cur = aut6(cur, w, cp)
                    if not on_eb(cur, b, cp):
                        violations += 1
                    if k < 6:
                        orb.append(cur)
                if cur != P:
                    violations += 1
                if sum(pt[0] for pt in orb) % cp != 0 or sum(pt[1] for pt in orb) % cp != 0:
                    violations += 1
                if P[0] != 0 and P[1] != 0:
                    if len(set(orb)) != 6:
                        violations += 1
                    else:
                        small_generic_orbits6 += 1
                small_point_checks += 1

    print("=== T-9462 (`ECDLP.R971J0.H3`): Order-6 Self-Automorphism via u = -omega Verifier ===")
    print(f"secp256k1 certified (unreduced [r]G=O, (-beta)^6=1): {secp_ok}, orbit checks: {secp_orbit_checks}/40")
    print(f"Small j=0 curves (5 primes): {small_point_checks} point checks ({small_generic_orbits6} generic size-6 orbits)")
    print(f"violations = {violations}")

    elapsed = time.perf_counter() - t0
    print(f"[stderr] elapsed_s={elapsed:.3f}", file=sys.stderr)

    result = {
        "task": "T-9462",
        "seed": SEED,
        "secp256k1_certified": secp_ok,
        "secp_orbit_checks": secp_orbit_checks,
        "small_curves_tested": len(small_primes),
        "small_point_checks": small_point_checks,
        "small_generic_orbits6": small_generic_orbits6,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
